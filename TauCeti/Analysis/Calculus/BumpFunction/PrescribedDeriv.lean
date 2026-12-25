/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded smooth functions with a prescribed derivative at a point

On a real normed space with smooth bump functions, a function bounded by one and supported in a
given ball can have any continuous linear functional as its derivative at the centre
(`TauCeti.exists_contDiff_tsupport_subset_hasFDerivAt`). So no bound on the derivative of a
smooth function at a point follows from a bound on the function and on its support.
-/

public section

open Metric
open scoped ContDiff

namespace TauCeti

/-- For every continuous linear functional `L` and every `r > 0` there is a smooth function
supported in the closed ball of radius `r` about `p` and bounded by one, with derivative `L` at `p`.
It is `x ↦ χ(x) sin (L (x - p))` for a bump `χ` centred at `p`. -/
theorem exists_contDiff_tsupport_subset_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [HasContDiffBump E] (p : E) {r : ℝ} (hr : 0 < r) (L : E →L[ℝ] ℝ) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ closedBall p r ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      HasFDerivAt f L p := by
  let χ : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x ↦ χ x * Real.sin (L (x - p)), χ.contDiff.mul (by fun_prop), ?_, fun x ↦ ?_, ?_⟩
  · exact (tsupport_mul_subset_left (f := χ)).trans χ.tsupport_eq.subset
  · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_mul χ.le_one (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  · have hs : HasFDerivAt (fun x ↦ Real.sin (L (x - p))) L p := by
      simpa using (L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).sin
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]

end TauCeti
