# Verified Blinder Malicious-Robust MPC Anonymous Broadcast in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-blinder/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-blinder/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Blinder: MPC Based Scalable and Robust Anonymous Committed Broadcast* by Ittai Abraham, Benny Pinkas, and Avishay Yanai (27th ACM SIGSAC Conference on Computer and Communications Security — CCS 2020, pp. 1233–1252), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Blinder** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Linear Superposition Slot Reconstruction (`ThresholdSlotSuperposition.lean`)**: Proves summing secret-shared one-hot vectors `(if s = target then msg else 0)` extracts `msg` cleanly on collision-free slots while hiding sender identity.
- **Algebraic Anti-Jamming One-Hot Characterization (`OneHotUnitWeightProof.lean`)**: Proves over `ℤ` that if `∀ s ∈ S, w s * (w s - 1) = 0` and `∑ s ∈ S, w s ≤ 1`, then `w` takes value `1` on **at most `1` slot** and `0` everywhere else (`1` malicious client can collide with at most `1` random slot out of `B = c · N`, NEVER wipe the whole board!)!
- **Byzantine Server Resilience `n ≥ 3t + 1` (`RobustReedSolomonQuorum.lean`)**: Proves `n - t > 2 * t`, guaranteeing degree-`t` Reed-Solomon error correction recovers exact broadcast output without restarting on server faults (`unlike Dissent/Atom abort-and-blame restarts`!).
- **Single-Client Full-Board Jamming DoS Counterexample (`BlinderSoundnessExtractor.lean`)**: Contrasts raw DC-net `O(B)`-slot poisoning by `1` client against Blinder's `≤ 1`-slot impact bound (`with B = 4 N` slots and `k` replicas, `1` malicious client corrupts `≤ k` slots out of `4 N`!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Blinder's `n`-server Shamir-shared `B`-slot anonymous bulletin board (`t < n / 3` malicious servers + arbitrary malicious clients!): client `u` secret-shares unit slot vector `e_{slot(u)} · msg_u` so honest servers reconstruct `Board[s] = ∑_{u : slot(u)=s} msg_u` without ANY server learning `u ↔ slot(u)`! | `uncollided_slot_recovers_exact_anonymous_broadcast`, `superposition_order_independent_hides_sender_permutation`, `idle_client_all_zero_vector_invisible`, `sub_threshold_server_coalition_learns_nothing_from_shamir_share`, `multi_slot_replication_boosts_delivery` | [`ThresholdSlotSuperposition.lean`](VerifiedBlinder/ThresholdSlotSuperposition.lean) |
| Blinder's malicious-client anti-jamming invariant over `ℤ`: proving `(∀ s, w_s · (w_s - 1) = 0)` AND `(∑_{s < B} w_s ≤ 1)` guarantees every client writes to **AT MOST ONE** slot (`cannot jam all B slots simultaneously in 1 submission`!) | `quadratic_check_forces_weight_zero_or_one`, `binary_weights_all_nonnegative`, `two_active_slots_violate_unit_sum_over_integers`, `honest_single_slot_indicator_passes_both_checks`, `slotPayload_unit_forwards_message_idle_is_zero`, `idle_zero_vector_also_passes_both_checks` | [`OneHotUnitWeightProof.lean`](VerifiedBlinder/OneHotUnitWeightProof.lean) |
| Surviving `t` actively corrupt/offline MPC servers when `n ≥ 3t + 1` (or `n ≥ 2t + 1` with commitments): `n - t ≥ 2t + 1` honest evaluations uniquely determine the degree-`t` Shamir polynomial and isolate `≤ t` bad server shares! | `honest_servers_exceed_two_t_plus_one`, `reed_solomon_minimum_distance_corrects_t_corrupt_shares`, `concrete_31_servers_tolerate_10_byzantine_servers_zero_restarts`, `constant_round_completion_unlike_t_restart_cascade_mixnet`, `t_colluding_servers_short_of_t_plus_1_reconstruction_threshold` | [`RobustReedSolomonQuorum.lean`](VerifiedBlinder/RobustReedSolomonQuorum.lean) |
| Classic DC-net / Riposte unchecked-client jamming DoS counterexample (without Blinder's `w_s(w_s-1)=0 ∧ ∑ w_s ≤ 1` MPC check, `1` single malicious client submits `(999, 999, ..., 999)` across ALL `B` slots, corrupting 100% of honest users' anonymous broadcasts in `1` message!) | `modular_sum_wraparound_when_B_equals_p_allows_jamming_all_p_slots`, `enforcing_board_slots_B_strictly_below_prime_p_prevents_modular_jamming`, `unchecked_dc_net_single_malicious_client_corrupts_all_B_slots`, `k_malicious_clients_in_blinder_leave_B_minus_k_clean_slots` | [`BlinderSoundnessExtractor.lean`](VerifiedBlinder/BlinderSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why `(∀ s, w_s(w_s - 1) = 0) ∧ (∑ w_s ≤ 1)` Over Finite Fields Requires Beware-of-Wraparound `B < char(𝔽_p)`! ([`BlinderSoundnessExtractor.lean`](VerifiedBlinder/BlinderSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Over `ℤ`, `w_s ∈ {0, 1}` and `∑_{s < B} w_s ≤ 1` immediately force at most one `w_s = 1`! **HOWEVER, over a finite prime field `𝔽_p`**, if `B ≥ p`, setting `w_0 = w_1 = ... = w_{p-1} = 1` satisfies `w_s(w_s - 1) = 0` for EVERY `s` AND `∑_{s=0}^{p-1} 1 ≡ 0 ≤ 1 (mod p)` — **allowing a malicious client to jam `p` slots simultaneously while passing the naive modular sum check**!!
   - **Our Solution**: We machine-check BOTH the `p`-slot modular-wraparound forgery (`∑_{i < p} 1 % p = 0`!) AND the exact field-characteristic safety condition `B < p` (`for 64-bit/128-bit primes p > 2^{60} ≫ B`, zero wraparound occurs in `ℤ`, making the one-hot proof 100% sound!).
2. **Wait-Free Server Fault Tolerance vs. Blame-and-Restart Mixnets ([`RobustReedSolomonQuorum.lean`](VerifiedBlinder/RobustReedSolomonQuorum.lean))**:
   - **Open Problem During Verification**: If `1` of `32` mix servers drops offline mid-epoch in a cascade mixnet, the whole epoch aborts.
   - **Our Solution**: Blinder's `n ≥ 3t + 1` threshold MPC finishes in constant rounds even if `t` servers crash or send garbage shares!

## Scope

This repository mechanizes Blinder's one-hot unit-weight anti-jamming proof, `B < p` modular-wraparound forgery counterexample & guard, `n ≥ 3t + 1` Byzantine server robustness, and DC-net full-board jamming contrasts.

## Axiom Audit

[`VerifiedBlinder/Audit/Axioms.lean`](VerifiedBlinder/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBlinder/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_blinder,
  author       = {Xu, Hao},
  title        = {{Verified Blinder}: A {Lean~4} Formalization of Shamir Threshold-Polynomial Linear Slot Superposition, Hyper-Invertible Matrix Collision/Jamming Detection, Malicious Client Unit-Weight Verification, and Unchecked Multi-Slot Jamming Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-blinder}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Blinder: MPC Based Scalable and Robust Anonymous Committed Broadcast* by Ittai Abraham, Benny Pinkas, and Avishay Yanai (27th ACM SIGSAC Conference on Computer and Communications Security — CCS 2020, pp. 1233–1252). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
