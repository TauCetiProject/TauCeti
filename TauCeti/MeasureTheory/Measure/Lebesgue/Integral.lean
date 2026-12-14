/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Integration after composition with absolute value

The even half-space formula reduces the integral of a vector-valued function of `|x|`
to an integral over the positive half-line.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integral over `ℝ` of `x ↦ f |x|` is twice the integral of `f` over `(0, ∞)`, for a
function `f` with values in any real normed space (Mathlib's `integral_comp_abs` is the
real-valued case). -/
theorem integral_comp_abs_eq_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} : ∫ x, f |x| = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  have h := setIntegral_halfSpace_of_even (μ := volume) (φ := fun x : ℝ => f |x|)
    (.of_forall fun x => by rw [abs_neg]) (L := ContinuousLinearMap.id ℝ ℝ)
    (by intro h; simpa using DFunLike.congr_fun h 1)
  -- The identity map reduces the half-space predicate to 0 ≤ x, defining Ici 0.
  change ∫ x in Ici (0 : ℝ), f |x| = _ at h
  rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi
    (g := f) fun x (hx : 0 < x) => by rw [abs_of_pos hx]] at h
  rw [h, smul_inv_smul₀ two_ne_zero]

end TauCeti
