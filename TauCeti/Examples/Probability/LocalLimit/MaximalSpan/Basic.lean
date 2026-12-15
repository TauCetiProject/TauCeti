/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import Mathlib.Probability.UniformOn

/-!
# Examples of integer laws of maximal span `d`

* The Rademacher law on `{-1, 1}`, and every `Ber(1, -1, p)` with `0 < p < 1`, has maximal span
  `2`, carried by `1 + 2ℤ`, which is also `-1 + 2ℤ`. It has no maximal span `1`, whatever the
  coset representative: the coset `1 + 2ℤ`, of span `2 > 1`, carries it.
* The uniform law on `{0, 2, 3}` has maximal span `1`.
* The uniform law on `{1, 4, 7}` has maximal span `3`, carried by `1 + 3ℤ`: the differences of its
  atoms generate `3ℤ`.
* A point mass has no maximal span.
-/

open MeasureTheory Measure ProbabilityTheory unitInterval

open scoped Pointwise

namespace TauCeti.Examples.MaximalSpan

variable {p : I}

/-- The Rademacher-type law `Ber(1, -1, p)`, `0 < p < 1`, has maximal span `2` on `1 + 2ℤ`. -/
example (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) : (Ber((1 : ℤ), -1, p)).HasMaximalSpan 1 2 := by
  rw [hasMaximalSpan_bernoulliMeasure_iff]
  norm_num [hp₀, hp₁]

/-- The same law has maximal span `2` on `-1 + 2ℤ`, which is the same coset. -/
example (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (Ber((1 : ℤ), -1, p)).HasMaximalSpan (-1) 2 := by
  rw [hasMaximalSpan_bernoulliMeasure_iff]
  norm_num [hp₀, hp₁]

/-- The Rademacher-type law `Ber(1, -1, p)` has no maximal span `1`, for any representative `c`. -/
example (c : ℤ) : ¬ (Ber((1 : ℤ), -1, p)).HasMaximalSpan c 1 := by
  rw [hasMaximalSpan_bernoulliMeasure_iff]
  norm_num

/-- The uniform law on `{0, 2, 3}` has maximal span `1`. -/
example : (uniformOn ({0, 2, 3} : Set ℤ)).HasMaximalSpan 0 1 :=
  hasMaximalSpan_one_iff.2 <|
    hasMaximalSpanOne_of_measure_singleton_ne_zero_of_measure_singleton_add_one_ne_zero (k := 2)
      (by simp [uniformOn_eq_zero_iff (Set.toFinite _)])
      (by norm_num [uniformOn_eq_zero_iff (Set.toFinite _)])

/-- The uniform law on `{1, 4, 7}` has maximal span `3`, carried by `1 + 3ℤ`. -/
example : (uniformOn ({1, 4, 7} : Set ℤ)).HasMaximalSpan 1 3 := by
  have hatom (k : ℤ) : uniformOn ({1, 4, 7} : Set ℤ) {k} ≠ 0 ↔ k = 1 ∨ k = 4 ∨ k = 7 := by
    rw [Ne, uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_singleton_eq_empty, not_not]
    simp
  rw [hasMaximalSpan_iff_closure_sub_eq_zmultiples]
  refine ⟨by norm_num, fun k hk ↦ ?_, le_antisymm ?_ ?_⟩
  · rcases (hatom k).1 hk with rfl | rfl | rfl <;> norm_num
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨k, hk, l, hl, rfl⟩
    rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
    rcases (hatom k).1 hk with rfl | rfl | rfl <;> rcases (hatom l).1 hl with rfl | rfl | rfl <;>
      norm_num
  · rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure ⟨4, (hatom 4).2 (by norm_num), 1, (hatom 1).2 (by norm_num),
      by norm_num⟩

/-- A point mass has no maximal span. -/
example (b c : ℤ) (d : ℕ) : ¬ (dirac b).HasMaximalSpan c d := by
  simp

end TauCeti.Examples.MaximalSpan
