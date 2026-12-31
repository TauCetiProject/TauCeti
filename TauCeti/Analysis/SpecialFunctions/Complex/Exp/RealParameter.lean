/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Complex exponentials with a real parameter

The derivative of `t ↦ exp(c * t)` for a complex constant `c` is taken with respect to
real time. This is the derivative used for complex integrating factors in real-time ODEs.
Along the real line `exp(c * t)` has modulus `e^{(Re c) t}`, so it decays as `t → ∞` exactly
when `Re c < 0`. For a real `y` with `|y| ≤ c`, the modulus of `exp (z * y)` is at most
`exp (‖z‖ * c)`, and `exp (i y)` lies within `2 min (|y|, 1)` of `1`. Off the real line, `e^{-itz}`
has modulus `e^{t Im z}` for real `t`.

## Main results

* `Complex.hasDerivAt_exp_mul_ofReal`: `t ↦ exp(c * t)` has derivative `c * exp(c * t)`.
* `Complex.norm_exp_mul_ofReal`: `‖exp(c * t)‖ = e^{(Re c) t}` for real `t`.
* `Complex.norm_exp_mul_ofReal_le`: `‖exp(z * y)‖ ≤ exp(‖z‖ * c)` when `|y| ≤ c`.
* `Complex.norm_exp_I_mul_ofReal_sub_one_le_two_mul_min`: `‖exp(i y) - 1‖ ≤ 2 min (|y|, 1)`.
* `TauCeti.norm_cexp_neg_I_mul`: `‖exp(-i t z)‖ = e^{t Im z}` for real `t`.
-/

public section

namespace Complex

/-- Differentiation of a complex exponential along a real parameter line. -/
theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ exp (c * r)) (c * exp (c * s)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal
  simpa [mul_comm] using h

/-- The values of a complex exponential along a real parameter line determine its exponent. -/
theorem eq_of_forall_exp_mul_ofReal_eq {a b : ℂ} (h : ∀ t : ℝ, exp (a * t) = exp (b * t)) :
    a = b :=
  TauCeti.eq_of_forall_exp_smul_eq fun t ↦ by
    simpa only [← exp_eq_exp_ℂ, real_smul, mul_comm] using h t

/-- Along the real line `exp(c * t)` has modulus `e^{(Re c) t}`. -/
theorem norm_exp_mul_ofReal (c : ℂ) (t : ℝ) : ‖exp (c * t)‖ = Real.exp (c.re * t) := by
  rw [norm_exp, re_mul_ofReal]

/-- For a real `y` with `|y| ≤ c`, the modulus of `exp (z y)` is at most `exp (‖z‖ c)`. -/
theorem norm_exp_mul_ofReal_le (z : ℂ) {y c : ℝ} (hy : |y| ≤ c) :
    ‖exp (z * y)‖ ≤ Real.exp (‖z‖ * c) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg z)

/-- For real `y`, `exp (i y)` lies within `2 min (|y|, 1)` of `1`. -/
theorem norm_exp_I_mul_ofReal_sub_one_le_two_mul_min (y : ℝ) :
    ‖exp (I * y) - 1‖ ≤ 2 * min |y| 1 := by
  rcases le_total |y| 1 with hy | hy
  · rw [min_eq_left hy]
    have h := norm_exp_sub_one_le (x := I * y) (by simpa using hy)
    simpa using h
  · rw [min_eq_right hy, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_I_mul_ofReal, norm_one]
    norm_num

end Complex

namespace TauCeti

/-- `|e^{-itz}| = e^{t Im z}` for real `t`. -/
theorem norm_cexp_neg_I_mul (t : ℝ) (z : ℂ) :
    ‖Complex.exp (-Complex.I * t * z)‖ = Real.exp (t * z.im) := by
  rw [Complex.norm_exp]
  simp

end TauCeti
