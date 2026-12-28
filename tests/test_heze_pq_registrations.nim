# beacon_chain
# Copyright (c) 2026 Status Research & Development GmbH
# Licensed and distributed under either of
#   * MIT license (license terms in the root directory or at https://opensource.org/licenses/MIT).
#   * Apache v2 license (license terms in the root directory or at https://www.apache.org/licenses/LICENSE-2.0).
# at your option. This file may not be copied, modified, or distributed except according to those terms.

{.push raises: [], gcsafe.}
{.used.}

# Validator PQ registration requests of one payload, applied together with
# ValidatorPQRegistrationIndex, against the spec's function applied one request
# at a time to the whole list.

import
  std/random,
  unittest2,
  ../beacon_chain/spec/[eth2_merkleization, helpers, state_transition_block],
  ../beacon_chain/spec/datatypes/heze,
  ../beacon_chain/validator_bucket_sort,
  ./testutil

const
  numValidators = 48
  stateSlot = Slot(1000) # epoch 31 on mainnet, 125 on minimal

func pubkeyOf(i: int): ValidatorPubKey =
  var blob: array[RawPubKeySize, byte]
  blob[0] = byte((i + 1) shr 8)
  blob[1] = byte(i + 1)
  ValidatorPubKey(blob: blob)

func addressOf(i: int): ExecutionAddress =
  result.data[18] = byte((i + 1) shr 8)
  result.data[19] = byte(i + 1)

func keyData(k, rest: byte): heze.Bytes80 =
  result.data[0] = k
  result.data[39] = k
  result.data[79] = rest

# Every seventh validator from 1 has exited, every seventh from 2 has BLS
# credentials, every seventh from 3 is not active yet, every seventh from 4 is
# exiting; the others are active with execution credentials.
proc newRegState(pre: openArray[heze.ValidatorPQRegistration]):
    ref heze.BeaconState =
  result = (ref heze.BeaconState)(slot: stateSlot)
  for i in 0 ..< numValidators:
    var v = Validator(
      pubkeyData: HashedValidatorPubKey.init(pubkeyOf(i)),
      exit_epoch: FAR_FUTURE_EPOCH, withdrawable_epoch: FAR_FUTURE_EPOCH)
    v.withdrawal_credentials.data[0] =
      if i mod 2 == 0: ETH1_ADDRESS_WITHDRAWAL_PREFIX
      else: COMPOUNDING_WITHDRAWAL_PREFIX
    v.withdrawal_credentials.data[12 .. 31] = addressOf(i).data
    case i mod 7
    of 1:
      v.exit_epoch = Epoch(20)
      v.withdrawable_epoch = Epoch(30)
    of 2: v.withdrawal_credentials.data[0] = BLS_WITHDRAWAL_PREFIX
    of 3: v.activation_epoch = FAR_FUTURE_EPOCH
    of 4:
      v.exit_epoch = stateSlot.epoch + 10
      v.withdrawable_epoch = stateSlot.epoch + 20
    else: discard
    discard result.validators.add v
    discard result.balances.add 0.Gwei
  for r in pre:
    discard result.validator_pq_registrations.add r

func selfRequest(i: int, k: byte, sweep = 0'u16): heze.ValidatorPQRegistrationRequest =
  heze.ValidatorPQRegistrationRequest(
    source_address: addressOf(i), validator_pubkey: pubkeyOf(i),
    pq_data: keyData(k, byte(sweep)), sweep_threshold: sweep)

func consolidationRequest(i, target: int): heze.ValidatorPQRegistrationRequest =
  result = heze.ValidatorPQRegistrationRequest(
    source_address: addressOf(i), validator_pubkey: pubkeyOf(i))
  result.pq_data.data[32 .. 79] = pubkeyOf(target).blob

func selfEntry(i: int, k: byte): heze.ValidatorPQRegistration =
  heze.ValidatorPQRegistration(
    validator_index: i.uint64, pq_data: keyData(k, 0),
    target_index: i.uint64, slot: Slot(7))

func consolidationEntry(i, target: int): heze.ValidatorPQRegistration =
  heze.ValidatorPQRegistration(
    validator_index: i.uint64, target_index: target.uint64, slot: Slot(7))

# process_validator_pq_registration_request of consensus-specs b7568632
# (specs/heze/beacon-chain.md), transcribed line by line.
func specProcess(
    state: var heze.BeaconState, request: heze.ValidatorPQRegistrationRequest) =
  func indexOf(state: heze.BeaconState, pubkey: ValidatorPubKey): int =
    for i in 0 ..< state.validators.len:
      if state.validators.item(i).pubkey == pubkey:
        return i
    -1

  let validator_index = state.indexOf(request.validator_pubkey)
  if validator_index < 0:
    return
  let validator = state.validators.item(validator_index)
  if validator.exit_epoch != FAR_FUTURE_EPOCH:
    return
  let prefix = validator.withdrawal_credentials.data[0]
  if prefix != ETH1_ADDRESS_WITHDRAWAL_PREFIX and
      prefix != COMPOUNDING_WITHDRAWAL_PREFIX:
    return
  if validator.withdrawal_credentials.data[12 .. 31] !=
      request.source_address.data:
    return

  var
    target_index: int
    pq_data: heze.Bytes80
  if request.pq_data.data[0 .. 31] != default(array[32, byte]):
    target_index = validator_index
    pq_data = request.pq_data
    for registration in state.validator_pq_registrations:
      if registration.validator_index == validator_index.uint64:
        continue
      if registration.pq_data.data[0 .. 39] == request.pq_data.data[0 .. 39]:
        return
  else:
    var blob: array[RawPubKeySize, byte]
    blob[0 .. 47] = request.pq_data.data[32 .. 79]
    target_index = state.indexOf(ValidatorPubKey(blob: blob))
    if target_index < 0:
      return
    if target_index == validator_index:
      return
    if request.sweep_threshold != 0:
      return
    let target_validator = state.validators.item(target_index)
    if not is_active_validator(target_validator, get_current_epoch(state)):
      return
    if target_validator.exit_epoch != FAR_FUTURE_EPOCH:
      return
    var registered = false
    for registration in state.validator_pq_registrations:
      if registration.target_index == registration.validator_index and
          registration.validator_index == target_index.uint64:
        registered = true
    if not registered:
      return

  for i in 0 ..< state.validator_pq_registrations.len:
    if state.validator_pq_registrations.item(i).validator_index ==
        validator_index.uint64:
      let registration = addr state.validator_pq_registrations.mitem(i)
      registration.pq_data = pq_data
      registration.target_index = target_index.uint64
      registration.sweep_threshold = request.sweep_threshold
      registration.slot = state.slot
      return
  discard state.validator_pq_registrations.add heze.ValidatorPQRegistration(
    validator_index: validator_index.uint64, pq_data: pq_data,
    target_index: target_index.uint64,
    sweep_threshold: request.sweep_threshold, slot: state.slot)

# Applies the requests as one payload, checks the registrations and the state
# root against the spec, and returns the number of registrations.
proc checkPayload(
    pre: openArray[heze.ValidatorPQRegistration],
    requests: openArray[heze.ValidatorPQRegistrationRequest]): int =
  let
    state = newRegState(pre)
    reference = newRegState(pre)
    bsv = sortValidatorBuckets(state.validators.asSeq)
  # Fill the hash caches first, as a running node has them
  discard hash_tree_root(state[])
  var index = ValidatorPQRegistrationIndex.init(state[], bsv[], requests)
  for j, request in requests:
    process_validator_pq_registration_request(state[], request, index, j)
    specProcess(reference[], request)
  flush(state[], index)
  check:
    state.validator_pq_registrations.asSeq ==
      reference.validator_pq_registrations.asSeq
    hash_tree_root(state[]) == hash_tree_root(reference[])
  state.validator_pq_registrations.len

suite "Heze validator PQ registrations in one payload" & preset():
  # Validators 0, 5, 6, 7, 12, 13 and 14 are active with execution credentials
  test "the key is the first 40 bytes of the PQ data":
    # Same first 32 bytes, different byte 39: different keys, both register.
    # Same first 40 bytes, different byte 40: the same key, the second is ignored.
    var a = selfRequest(0, 1)
    a.pq_data.data[0 .. 31] = default(array[32, byte])
    a.pq_data.data[5] = 9
    var b = a
    b.validator_pubkey = pubkeyOf(5)
    b.source_address = addressOf(5)
    b.pq_data.data[39] = 2
    var c = a
    c.validator_pubkey = pubkeyOf(6)
    c.source_address = addressOf(6)
    c.pq_data.data[40] = 7
    check:
      checkPayload([], [a, b]) == 2
      checkPayload([], [a, c]) == 1

  test "same key from two validators":
    check checkPayload([], [selfRequest(0, 1), selfRequest(5, 1)]) == 1
  test "same key from one validator twice":
    check checkPayload([], [selfRequest(0, 1), selfRequest(0, 1, 3)]) == 1
  test "key freed, then taken":
    check checkPayload(
      [selfEntry(0, 1)], [selfRequest(0, 2), selfRequest(5, 1)]) == 2
  test "key taken before it is freed":
    check checkPayload(
      [selfEntry(0, 1)], [selfRequest(5, 1), selfRequest(0, 2)]) == 1
  test "key registered and freed in the payload, then taken":
    check checkPayload(
      [], [selfRequest(0, 1), selfRequest(0, 2), selfRequest(5, 1)]) == 2
  test "consolidation target registers before":
    check checkPayload(
      [], [selfRequest(6, 1), consolidationRequest(0, 6)]) == 2
  test "consolidation target registers after":
    check checkPayload(
      [], [consolidationRequest(0, 6), selfRequest(6, 1)]) == 1
  test "consolidation target became a consolidation before":
    check checkPayload(
      [selfEntry(6, 1), selfEntry(7, 2)],
      [consolidationRequest(6, 7), consolidationRequest(0, 6)]) == 2
  test "consolidation target became a consolidation after":
    check checkPayload(
      [selfEntry(6, 1), selfEntry(7, 2)],
      [consolidationRequest(0, 6), consolidationRequest(6, 7)]) == 3
  test "consolidation back to a self registration":
    check checkPayload(
      [selfEntry(7, 2), consolidationEntry(6, 7)],
      [selfRequest(6, 2), selfRequest(6, 3)]) == 2
  test "ignored requests":
    var
      wrongAddress = selfRequest(5, 9)
      sweep = consolidationRequest(5, 0)
    wrongAddress.source_address = addressOf(6)
    sweep.sweep_threshold = 1
    check checkPayload([selfEntry(0, 1)], [
      selfRequest(60, 9),           # unknown validator
      selfRequest(1, 9),            # exited
      selfRequest(2, 9),            # BLS credentials
      wrongAddress,
      consolidationRequest(5, 5),   # into itself
      consolidationRequest(5, 3),   # target not active
      consolidationRequest(5, 4),   # target exiting
      consolidationRequest(5, 60),  # unknown target
      sweep,
      consolidationRequest(5, 6)]) == 1 # target not registered

  test "list grows past a level of the progressive tree":
    # 1 + 4 + 16 + 64 + 256 = 341 entries fill five levels
    var pre: seq[heze.ValidatorPQRegistration]
    for i in 0 ..< 335:
      pre.add heze.ValidatorPQRegistration(
        validator_index: uint64(100 + i), pq_data: keyData(200, byte(i)),
        target_index: uint64(100 + i), slot: Slot(7))
    check checkPayload(pre, [
      selfRequest(0, 1), selfRequest(5, 2), selfRequest(6, 3),
      selfRequest(7, 4), selfRequest(12, 5), selfRequest(13, 6),
      selfRequest(14, 7), selfRequest(0, 8)]) == 342

  test "random payloads":
    for seed in 0 ..< 400:
      var
        rng = initRand(seed)
        pre: seq[heze.ValidatorPQRegistration]
        used: set[0 .. numValidators - 1]
      for _ in 0 ..< rng.rand(19):
        let i = rng.rand(numValidators - 1)
        if i in used:
          continue
        used.incl i
        let target = rng.rand(numValidators - 1)
        if target != i and rng.rand(2) == 0:
          pre.add consolidationEntry(i, target)
        else:
          pre.add selfEntry(i, byte(1 + rng.rand(11)))
      var requests: seq[heze.ValidatorPQRegistrationRequest]
      for _ in 0 ..< rng.rand(63):
        let i = rng.rand(numValidators + 1) # two unknown validators
        var request =
          if rng.rand(3) == 0:
            consolidationRequest(i, rng.rand(numValidators + 1))
          else:
            selfRequest(i, byte(1 + rng.rand(11)), rng.rand(2).uint16)
        if rng.rand(19) == 0:
          request.source_address = addressOf(rng.rand(numValidators - 1))
        requests.add request
      discard checkPayload(pre, requests)
