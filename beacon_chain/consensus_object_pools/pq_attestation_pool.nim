# beacon_chain
# Copyright (c) 2026 Status Research & Development GmbH
# Licensed and distributed under either of
#   * MIT license (license terms in the root directory or at https://opensource.org/licenses/MIT).
#   * Apache v2 license (license terms in the root directory or at https://www.apache.org/licenses/LICENSE-2.0).
# at your option. This file may not be copied, modified, or distributed except according to those terms.

{.push raises: [], gcsafe.}

## Attestation pool for Izar.
##
## Attestations are not aggregated on the network: the pool keeps the
## `SingleAttestation`s received, with their XMSS signature, and a proposer
## makes the attestations of its block from them, one per data, with a
## signature for each attester.
##
## https://github.com/ethereum/consensus-specs/blob/v1.7.3/specs/izar/validator.md#attestations

import
  std/[algorithm, sets, tables],
  chronicles,
  ../spec/[beaconstate, forks],
  ./[blockchain_dag, spec_cache]

logScope: topics = "pq_attpool"

const PoolLookbackSlots = 2 * SLOTS_PER_EPOCH

type
  PqPackingStats* = object
    ## What `getAttestationsForBlock` did, for the measurement events
    eligibleCore*, eligibleOrbit*: int
      ## Single attestations that could have gone in the block
    selectedCore*, selectedOrbit*: int
      ## Signatures that went in
    slashingSignatures*: int
    signatureBudget*: int

  PqAttestationGroup = object
    data: AttestationData
    singles: Table[uint64, PqSingleAttestation]
      ## Attester index -> the first single attestation of the attester with
      ## this data

  PqAttestationPool* = object
    dag: ChainDAGRef
    groups: Table[Eth2Digest, PqAttestationGroup]
      ## By `hash_tree_root(data)`

func init*(T: type PqAttestationPool, dag: ChainDAGRef): T =
  T(dag: dag)

proc addSingleAttestation*(
    pool: var PqAttestationPool, attestation: PqSingleAttestation) =
  ## Record a (verified) single attestation. The first one of each attester
  ## for each data is kept: XMSS signatures are not unique, and any one does.
  let data_root = hash_tree_root(attestation.data)
  discard pool.groups.mgetOrPut(data_root, PqAttestationGroup(
    data: attestation.data)).singles.hasKeyOrPut(
      attestation.attester_index, attestation)

func singleAttestationCount*(pool: PqAttestationPool): int =
  var res = 0
  for group in pool.groups.values:
    res += group.singles.len
  res

proc prune*(pool: var PqAttestationPool, wallSlot: Slot) =
  var toDel: seq[Eth2Digest]
  for data_root, group in pool.groups:
    if group.data.slot + PoolLookbackSlots < wallSlot:
      toDel.add data_root
  for data_root in toDel:
    pool.groups.del data_root

# https://github.com/ethereum/consensus-specs/blob/v1.7.3/specs/izar/validator.md#attestations
proc getAttestationsForBlock*(
    pool: PqAttestationPool, state: izar.BeaconState, cache: var StateCache,
    attester_slashings: openArray[izar.AttesterSlashing],
    stats: var PqPackingStats): seq[izar.Attestation] =
  ## `compute_block_attestations`: the attestations of a block on ``state``,
  ## made from the single attestations of the pool, within the signatures that
  ## the block's ``attester_slashings`` leave.
  ##
  ## Choose the group earning the most new rewards within both remaining
  ## signature budgets. The signatures were verified when the single
  ## attestations were received, against the same public keys: those of
  ## ``state`` are those of the validators then, as public keys do not change.
  type Vote = object
    index: uint64
    flags: set[TimelyFlag]
    base, value: uint64
    orbit: bool
  type Candidate = object
    data: AttestationData
    data_root: Eth2Digest
    attesters: seq[Vote]

  let
    current_epoch = get_current_epoch(state)
    parent_slot = state.latest_execution_payload_bid.slot

  var candidates: seq[Candidate]
  # Rank in fixed-point balance increments. The common reward factor would
  # require scanning the entire registry just to resolve rounding ties.
  const increment = 1024.Gwei
  for data_root, group in pool.groups:
    let
      data = group.data
      target_epoch = check_attestation_data(state, data).valueOr:
        continue
      inclusion_delay = state.slot - data.slot
      flags = get_attestation_participation_flag_indices(
        state, data, inclusion_delay, parent_slot)
    if flags == {}:
      continue

    let committees_per_slot =
      get_committee_count_per_slot(state, target_epoch, cache)
    var candidate = Candidate(data: data, data_root: data_root)
    for attester_index, single in group.singles:
      if single.committee_index >= committees_per_slot:
        continue
      var in_committee = false
      for _, validator_index in get_beacon_committee(
          state, data.slot, CommitteeIndex(single.committee_index), cache):
        if validator_index.uint64 == attester_index:
          in_committee = true
          break
      if not in_committee:
        continue
      let participation =
        if target_epoch == current_epoch:
          state.current_epoch_participation[attester_index]
        else:
          state.previous_epoch_participation[attester_index]
      var missing: set[TimelyFlag]
      for flag in flags:
        if not participation.has_flag(flag):
          missing.incl flag
      if missing != {}:
        let
          base = get_attester_base_reward(state, ValidatorIndex(attester_index),
            target_epoch, increment)
          orbit = state.has_attesting_set(target_epoch) and
            state.get_attesting_set(target_epoch).orbit.binarySearch(
              attester_index) >= 0
        candidate.attesters.add Vote(index: attester_index, flags: missing,
          base: uint64(base), orbit: orbit)
        if orbit:
          inc stats.eligibleOrbit
        else:
          inc stats.eligibleCore
    if candidate.attesters.len == 0:
      continue

    candidates.add candidate

  candidates.sort(proc(a, b: Candidate): int =
    # The same attestations each time for the same pool
    for i in 0 ..< a.data_root.data.len:
      result = cmp(a.data_root.data[i], b.data_root.data[i])
      if result != 0: return)

  # `group_single_attestations`
  var slashing_signature_count = 0'u64
  for attester_slashing in attester_slashings:
    slashing_signature_count +=
      attester_slashing.attestation_1.attesting_indices.lenu64 +
      attester_slashing.attestation_2.attesting_indices.lenu64
  let signature_budget =
    if slashing_signature_count >= MAX_ATTESTATION_SIGNATURES_PER_BLOCK:
      0'u64
    else:
      MAX_ATTESTATION_SIGNATURES_PER_BLOCK - slashing_signature_count
  stats.slashingSignatures = slashing_signature_count.int
  stats.signatureBudget = signature_budget.int

  var
    res: seq[izar.Attestation]
    signature_count = 0'u64
    orbit_signature_count = 0'u64
    credited: Table[(Epoch, uint64), set[TimelyFlag]]
  let candidateCount = candidates.len
  while candidates.len > 0:
    if signature_count == signature_budget or
        res.lenu64 == MAX_ATTESTATIONS_IZAR:
      break
    var best = -1
    var highest = 0'u64
    var bestCost = 1'u64
    let
      left = signature_budget - signature_count
      places = MAX_ATTESTATIONS_IZAR - res.lenu64
    # Compare reward per signature. When data are scarce, charge each
    # group at least one place's share of the remaining signatures.
    var available = 0'u64
    for c in candidates:
      available += c.attesters.lenu64
    let floorCost =
      if available <= left: left
      elif candidates.lenu64 <= places: 1'u64
      else: (left + places - 1) div places
    for i, c in candidates.mpairs:
      for vote in c.attesters.mitems:
        vote.value = 0
        for flag in vote.flags - credited.getOrDefault((c.data.target.epoch, vote.index)):
          vote.value += vote.base * PARTICIPATION_FLAG_WEIGHTS_IZAR[flag]
      c.attesters.sort(proc(a, b: Vote): int =
        result = cmp(b.value, a.value)
        if result == 0: result = cmp(a.index, b.index))
      var
        score = 0'u64
        used = signature_count
        orbitUsed = orbit_signature_count
      for vote in c.attesters:
        if used == signature_budget or vote.value == 0: break
        if vote.orbit:
          if orbitUsed == MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK: continue
          inc orbitUsed
        inc used
        score += vote.value
      let cost = max(floorCost, used - signature_count)
      if score * bestCost > highest * cost or
          (score * bestCost == highest * cost and score > highest):
        highest = score
        bestCost = cost
        best = i
    if best < 0: break
    let candidate = move(candidates[best])
    candidates.delete(best)
    let epoch = candidate.data.slot.epoch
    let singles = pool.groups.getOrDefault(candidate.data_root).singles
    var group: seq[PqSingleAttestation]
    for vote in candidate.attesters:
      if signature_count == signature_budget or vote.value == 0:
        break
      if vote.orbit:
        if orbit_signature_count == MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK:
          continue
        inc orbit_signature_count
        inc stats.selectedOrbit
      else:
        inc stats.selectedCore
      credited.mgetOrPut((epoch, vote.index), {}).incl vote.flags
      group.add singles.getOrDefault(vote.index)
      inc signature_count
    group.sort(proc(a, b: PqSingleAttestation): int =
      cmp(a.attester_index, b.attester_index))

    # `compute_attestation_from_group`
    var
      committee_indices: seq[uint64]
      attester_indices: HashSet[uint64]
    for single in group:
      attester_indices.incl single.attester_index
      if single.committee_index notin committee_indices:
        committee_indices.add single.committee_index
    committee_indices.sort()

    var
      attestation = izar.Attestation(data: candidate.data)
      bits: seq[bool]
    for committee_index in committee_indices:
      attestation.committee_bits[committee_index.int] = true
      for _, validator_index in get_beacon_committee(
          state, candidate.data.slot, CommitteeIndex(committee_index), cache):
        bits.add validator_index.uint64 in attester_indices
    attestation.aggregation_bits = gloas.AggregationBits.init(bits.len)
    for i, bit in bits:
      if bit:
        attestation.aggregation_bits.setBit(i)
    for single in group:
      attestation.signature.add single.signature
    res.add attestation

  debug "Attestations for block",
    slot = state.slot, attestations = res.len, signatures = signature_count,
    candidates = candidateCount
  res

proc getAttestationsForBlock*(
    pool: PqAttestationPool, state: izar.BeaconState, cache: var StateCache,
    attester_slashings: openArray[izar.AttesterSlashing]): seq[izar.Attestation] =
  var stats: PqPackingStats
  pool.getAttestationsForBlock(state, cache, attester_slashings, stats)
