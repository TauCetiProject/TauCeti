/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Affine rescaling with a complex square root

Dilating by the inverse square root of the modulus leaves only the
principal square root of the direction as a scalar factor.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The affine substitution `t = a + s/√|z|`; for `z = 0` both sides are `0`. -/
theorem cpow_smul_integral_eq (f : ℝ → E) (a : ℝ) (z : ℂ) :
    z ^ (1 / 2 : ℂ) • ∫ t, f t =
      (z / ‖z‖) ^ (1 / 2 : ℂ) • ∫ s, f (a + (√‖z‖)⁻¹ * s) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hr : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h1 : z ^ (1 / 2 : ℂ) = (z / ‖z‖) ^ (1 / 2 : ℂ) * (√‖z‖ : ℂ) := by
    nth_rewrite 1 [← mul_div_cancel₀ z hr]
    rw [ofReal_mul_cpow (norm_nonneg z), Real.sqrt_eq_rpow, ofReal_cpow (norm_nonneg z), mul_comm]
    norm_num
  rw [Measure.integral_comp_inv_mul_left (fun s ↦ f (a + s)), integral_add_left_eq_self f a, h1,
    mul_smul, abs_of_nonneg (Real.sqrt_nonneg _), coe_smul]

end TauCeti
