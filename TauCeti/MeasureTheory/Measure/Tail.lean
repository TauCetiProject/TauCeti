/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Elementary tail bounds

## Main results

* `TauCeti.measureReal_le_abs_le_add`: the tail event of an absolute value is the union of the
  upper and lower tails, so its measure is at most the sum of their measures.
* `TauCeti.measureReal_le_and_le_le_of_le_mul_pow`: if the point masses of a variable with values in
  `ℕ` are at most `C ρ ^ t` for `k ≤ t ≤ m`, then the event that it lies between `k` and `m` has
  measure at most `C ρ ^ k / (1 - ρ)`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The measure of the event `ε ≤ |f|` is at most the sum of the measures of the upper tail
`ε ≤ f` and the lower tail `ε ≤ -f`. -/
theorem measureReal_le_abs_le_add {f : Ω → ℝ} {ε : ℝ} :
    μ.real {ω | ε ≤ |f ω|} ≤
      μ.real {ω | ε ≤ f ω} + μ.real {ω | ε ≤ -f ω} := by
  have hset : {ω | ε ≤ |f ω|} = {ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_abs'.1 h with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl h'
    · rintro (h | h)
      · exact le_abs'.2 (Or.inr h)
      · exact le_abs'.2 (Or.inl (by linarith))
  rw [hset]
  exact measureReal_union_le _ _

/-- **A geometric tail bound.** If the measure of the event `X = t` is at most `C ρ ^ t` for every
`t` between `k` and `m`, with `0 ≤ ρ < 1`, then the measure of the event `k ≤ X ≤ m` is at most the
sum `C ρ ^ k / (1 - ρ)` of the whole geometric series from `t = k` on. -/
theorem measureReal_le_and_le_le_of_le_mul_pow {X : Ω → ℕ} {k m : ℕ} {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ t, k ≤ t → t ≤ m → μ.real {ω | X ω = t} ≤ C * ρ ^ t) :
    μ.real {ω | k ≤ X ω ∧ X ω ≤ m} ≤ C * ρ ^ k / (1 - ρ) := by
  have hset : {ω | k ≤ X ω ∧ X ω ≤ m} = ⋃ t ∈ Finset.Ico k (m + 1), {ω | X ω = t} := by
    ext ω
    simp
  rw [hset]
  calc _ ≤ ∑ t ∈ Finset.Ico k (m + 1), μ.real {ω | X ω = t} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.Ico k (m + 1), C * ρ ^ t := Finset.sum_le_sum fun t ht ↦
        h t (Finset.mem_Ico.1 ht).1 (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 ht).2)
    _ ≤ C * (ρ ^ k / (1 - ρ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ0 hρ) hC
    _ = _ := (mul_div_assoc _ _ _).symm

end TauCeti
