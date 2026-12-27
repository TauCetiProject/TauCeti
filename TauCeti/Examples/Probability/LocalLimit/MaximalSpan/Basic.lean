/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.One

/-!
# Examples of integer laws of maximal span `d`

* The Rademacher law on `{-1, 1}`, and every `Ber(1, -1, p)` with `0 < p < 1`, has maximal span
  `2`, carried by `1 + 2ℤ`, which is also `-1 + 2ℤ`. It has no maximal span `1`, whatever the
  coset representative: the coset `1 + 2ℤ`, of span `2 > 1`, carries it.
* The uniform law on `{0, 2, 3}` has maximal span `1`.
* The uniform law on `{1, 4, 7}` has maximal span `3`, carried by `1 + 3ℤ`: the differences of its
  atoms generate `3ℤ`.
* A point mass has no maximal span, and neither has a multiple of a point mass. The uniform law on a
  finite set with at least two elements has one.
* For `0 < p < 1`, the image of `Ber(1, -1, p)` in `ℝ` is carried by no coset `x + hℤ` with real `x`
  and `h > 2`.
-/

open MeasureTheory Measure ProbabilityTheory unitInterval

open scoped ENNReal Pointwise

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

/-- The uniform law on a finite set with two distinct elements has a maximal span. -/
example {s : Set ℤ} (hs : s.Finite) {k l : ℤ} (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l) :
    ∃ c d, (uniformOn s).HasMaximalSpan c d := by
  refine exists_hasMaximalSpan_iff.2 fun b h ↦ hkl ?_
  rw [uniformOn_eq_zero_iff hs, ← Set.disjoint_iff_inter_eq_empty,
    Set.disjoint_compl_right_iff_subset] at h
  exact (h hk).trans (h hl).symm

/-- No multiple `r δ_b` of a point mass has a maximal span. For `r = 2` it is not a point mass: for
measures that are not probability measures, the criterion is that no single point carries them. -/
example (b : ℤ) : (∀ r : ℝ≥0∞, ¬ ∃ c d, (r • dirac b).HasMaximalSpan c d) ∧
    ¬ IsDegenerate ((2 : ℝ≥0∞) • dirac b) := by
  refine ⟨fun r h ↦ exists_hasMaximalSpan_iff.1 h b (by simp), fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := isDegenerate_iff.1 h
  simpa using congrArg (· Set.univ) hc

/-- For `0 < p < 1`, no coset `x + hℤ` of the real line with `h > 2` carries the law
`Ber(1, -1, p)`. -/
example (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {x h : ℝ} (hh : 2 < h) :
    (Ber((1 : ℤ), -1, p)).map (Int.cast : ℤ → ℝ) {y | ¬ ∃ j : ℤ, y = x + h * j} ≠ 0 :=
  (hasMaximalSpan_iff_map_intCast.1 (hasMaximalSpan_bernoulliMeasure (by norm_num) hp₀ hp₁)).2.2
    x h (by norm_num [hh])

end TauCeti.Examples.MaximalSpan
