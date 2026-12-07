import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VerifiedBlinder.OneHotUnitWeightProof

/-- Payload written into slot `s`: the integer weight times the message scalar. -/
def slotPayload (w : ℕ → ℤ) (m : ℤ) (s : ℕ) : ℤ :=
  w s * m

/-- The quadratic check `x * (x - 1) = 0` holds over `ℤ` exactly for the bits `0` and `1`. -/
theorem quadratic_check_forces_weight_zero_or_one (x : ℤ) :
    x * (x - 1) = 0 ↔ (x = 0 ∨ x = 1) := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · left
      exact h0
    · right
      omega
  · rintro (rfl | rfl) <;> ring

/-- Every integer that passes the quadratic check is nonnegative. -/
theorem binary_weights_all_nonnegative (w : ℤ) (h : w * (w - 1) = (0 : ℤ)) : 0 ≤ w := by
  rcases (quadratic_check_forces_weight_zero_or_one w).mp h with rfl | rfl <;> omega

/-- Two distinct unit weights already sum to at least `2`, so the unit-sum check forbids them. -/
theorem two_active_slots_violate_unit_sum_over_integers
    (B : ℕ) (w : ℕ → ℤ) (i j : ℕ)
    (hi : i ∈ Finset.range B) (hj : j ∈ Finset.range B) (hne : i ≠ j)
    (hwi : w i = 1) (hwj : w j = 1)
    (hnn : ∀ s ∈ Finset.range B, 0 ≤ w s) :
    2 ≤ ∑ s ∈ Finset.range B, w s := by
  have hsub : ({i, j} : Finset ℕ) ⊆ Finset.range B := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hi
    · exact hj
  have hpair : ∑ s ∈ ({i, j} : Finset ℕ), w s = w i + w j :=
    Finset.sum_pair hne
  have hle :
      ∑ s ∈ ({i, j} : Finset ℕ), w s ≤ ∑ s ∈ Finset.range B, w s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ => hnn s hs)
  have htwo : (2 : ℤ) = ∑ s ∈ ({i, j} : Finset ℕ), w s := by
    rw [hpair, hwi, hwj]
    norm_num
  exact le_of_eq_of_le htwo hle

/-- An honest client that marks a single in-range slot with weight `1` passes both checks. -/
theorem honest_single_slot_indicator_passes_both_checks (B target : ℕ) (ht : target < B) :
    let w := fun s => if s = target then (1 : ℤ) else 0
    (∀ s, w s * (w s - 1) = 0) ∧ (∑ s ∈ Finset.range B, w s = 1) := by
  constructor
  · intro s
    dsimp
    split_ifs <;> ring
  · rw [Finset.sum_eq_single_of_mem (a := target) (Finset.mem_range.mpr ht)
      (fun s _ hs => by simp [hs])]
    simp

/-- A unit weight forwards the message and a zero weight contributes nothing. -/
theorem slotPayload_unit_forwards_message_idle_is_zero (m : ℤ) :
    slotPayload (fun _ => (1 : ℤ)) m 0 = m ∧
      slotPayload (fun _ => (0 : ℤ)) m 0 = 0 := by
  unfold slotPayload
  constructor <;> ring

/-- The all-zero weight vector is binary and satisfies the at-most-one sum bound. -/
theorem idle_zero_vector_also_passes_both_checks (B : ℕ) :
    (∀ _s : ℕ, (0 : ℤ) * ((0 : ℤ) - 1) = 0) ∧
      (∑ _s ∈ Finset.range B, (0 : ℤ) ≤ 1) := by
  simp

end VerifiedBlinder.OneHotUnitWeightProof
