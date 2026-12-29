/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Integration after composition with absolute value

The radial integral formula reduces the integral of a vector-valued function of `|x|`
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
  simpa only [Real.norm_eq_abs, Module.finrank_self, Real.volume_real_ball zero_le_one,
    mul_one, Nat.sub_self, pow_zero, one_smul] using
    integral_fun_norm_addHaar (volume : Measure ℝ) f

end TauCeti

/-- The integral of an even function over `ℝ` is twice its integral over the positive half-line. -/
theorem Function.Even.integral_eq_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Even f) : ∫ x, f x = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  calc
    ∫ x, f x = ∫ x, f |x| := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      rcases abs_choice x with hx | hx <;> simp only [hx, hf x]
    _ = _ := TauCeti.integral_comp_abs_eq_two_smul
