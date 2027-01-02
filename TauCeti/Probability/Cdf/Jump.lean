/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF

/-!
# Jumps of cumulative distribution functions

A cumulative distribution function is monotone and right-continuous, so where it is not continuous
it jumps, from its left limit to its value, and it takes no value strictly in between.

## Main statements

* `ProbabilityTheory.exists_forall_cdf_notMem_Ioo_of_not_continuous`: a discontinuous cumulative
  distribution function omits a nonempty open interval in `[0, 1]`.
-/

public section

open Function MeasureTheory Set

namespace ProbabilityTheory

/-- A discontinuous cumulative distribution function jumps, and so omits a nonempty open interval
in `[0, 1]`. -/
theorem exists_forall_cdf_notMem_Ioo_of_not_continuous {μ : Measure ℝ}
    (h : ¬Continuous (cdf μ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ ∀ x, cdf μ x ∉ Ioo a b := by
  have hmono := monotone_cdf μ
  obtain ⟨x, hx⟩ : ∃ x, ¬ContinuousAt (cdf μ) x := by simpa [continuous_iff_continuousAt] using h
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq] at hx
  refine ⟨leftLim (cdf μ) x, cdf μ x, (cdf_nonneg μ _).trans (hmono.le_leftLim (sub_one_lt x)),
    cdf_le_one μ x, (hmono.leftLim_le le_rfl).lt_of_ne hx, fun y hy ↦ ?_⟩
  rcases lt_or_ge y x with hyx | hxy
  · exact hy.1.not_ge (hmono.le_leftLim hyx)
  · exact hy.2.not_ge (hmono hxy)

end ProbabilityTheory
