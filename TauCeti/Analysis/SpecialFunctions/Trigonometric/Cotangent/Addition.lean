/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cotangent differences and reciprocal sines

The real cotangent has totalized value zero at `0`. Away from the poles, a difference of
cotangents has a common denominator given by the product of the two sines. The sign change
of reciprocal sine under argument swap and the bound on cotangent times reciprocal sine
are used to cancel and bound mixed terms in the spectral proof of Hilbert's inequality.
-/

public section

namespace Complex

/-- The difference of two complex cotangents away from their poles. -/
theorem cot_sub_cot {x y : ℂ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) :
    cot x - cot y = sin (y - x) / (sin x * sin y) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_sub_div _ _ hx hy, sin_sub]
  ring

end Complex

namespace Real

/-- The totalized real cotangent is zero at `0`. -/
@[simp]
theorem cot_zero : cot 0 = 0 := by
  simp [cot_eq_cos_div_sin]

/-- The difference of two real cotangents away from their poles. -/
theorem cot_sub_cot {x y : ℝ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) :
    cot x - cot y = sin (y - x) / (sin x * sin y) := by
  apply Complex.ofReal_injective
  push_cast
  exact Complex.cot_sub_cot
    (by simpa only [← Complex.ofReal_sin, Complex.ofReal_ne_zero] using hx)
    (by simpa only [← Complex.ofReal_sin, Complex.ofReal_ne_zero] using hy)

/-- Swapping the arguments of a difference negates its cosecant, including at the poles
where the inverse is zero. -/
theorem inv_sin_sub_eq_neg_inv_sin_sub (a b : ℝ) : (sin (b - a))⁻¹ = -(sin (a - b))⁻¹ := by
  rw [← neg_sub a b, sin_neg, inv_neg]

/-- The absolute value of cotangent times cosecant is bounded by the square of cosecant,
including at the poles where both are zero. -/
theorem abs_cot_mul_inv_sin_le_inv_sin_sq (x : ℝ) : |cot x * (sin x)⁻¹| ≤ (sin x)⁻¹ ^ 2 := by
  have h : cot x * (sin x)⁻¹ = cos x * (sin x)⁻¹ ^ 2 := by
    simp only [cot_eq_cos_div_sin, div_eq_mul_inv]
    ring
  calc
    |cot x * (sin x)⁻¹| = |cos x| * (sin x)⁻¹ ^ 2 := by
      simp only [h, abs_mul, abs_of_nonneg (sq_nonneg ((sin x)⁻¹))]
    _ ≤ (sin x)⁻¹ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one x)

end Real
