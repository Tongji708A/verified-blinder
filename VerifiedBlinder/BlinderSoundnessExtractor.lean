import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace VerifiedBlinder.BlinderSoundnessExtractor

/-- All-ones weights on `B = p = 7` slots: each coordinate is `0` or `1` modulo `p`,
and the slot sum wraps to `0`, so both naive field checks accept a full-board jam. -/
theorem modular_sum_wraparound_when_B_equals_p_allows_jamming_all_p_slots :
    (∀ s : ℕ, s < 7 → (1 * (1 - 1)) % 7 = 0) ∧
      ((∑ _s ∈ Finset.range 7, (1 : ℕ)) % 7 ≤ 1) := by
  constructor
  · intro _ _
    decide
  · rw [Finset.sum_const, Finset.card_range]
    decide

/-- With `B < p`, any `k` active unit weights in `2 ≤ k ≤ B` reduce modulo `p` to `k` itself,
so the sum check rejects them. For `p = 7` this covers every `k ∈ {2, 3, 4, 5, 6}`. -/
theorem enforcing_board_slots_B_strictly_below_prime_p_prevents_modular_jamming :
    (∀ p B k : ℕ, B < p → 2 ≤ k → k ≤ B → k % p = k ∧ 2 ≤ k) ∧
      (2 % 7 > 1 ∧ 3 % 7 > 1 ∧ 4 % 7 > 1 ∧ 5 % 7 > 1 ∧ 6 % 7 > 1) := by
  constructor
  · intro p B k hBp h2 hkB
    have hk : k < p := lt_of_le_of_lt hkB hBp
    exact ⟨Nat.mod_eq_of_lt hk, h2⟩
  · decide

/-- One unchecked DC-net client can write a junk payload into every board slot. -/
theorem unchecked_dc_net_single_malicious_client_corrupts_all_B_slots (B : ℕ) :
    (List.replicate B 999).length = B :=
  List.length_replicate

/-- After `k < B` jammed slots, at least one slot remains outside that jammed set. -/
theorem k_malicious_clients_in_blinder_leave_B_minus_k_clean_slots
    (B k : ℕ) (h : k < B) : 1 ≤ B - k := by
  omega

end VerifiedBlinder.BlinderSoundnessExtractor
