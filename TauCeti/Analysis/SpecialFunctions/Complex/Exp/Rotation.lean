/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Imaginary parts of rotated complex numbers

For a real angle `x`, the sign of `Im (w · exp (-ix))` tells on which side of the line through `0`
and `exp (ix)`, directed towards `exp (ix)`, the complex number `w` lies: it is positive to the left
of the line and negative to the right.

## Main results

* `Complex.sin_sub_mul_im_mul_exp`: the linear relation between the imaginary parts of the rotations
  of `w` by three angles.
* `Complex.im_mul_exp_nonneg_of_mem_Icc`: a number on or to the left of the lines at angles `a` and
  `b`, where `b < a + π`, is on or to the left of every line at an angle in `[a, b]`.
* `Complex.im_mul_exp_add_pi`: rotation by a further half turn changes the sign.
-/

public section

open scoped Real

namespace Complex

/-- The imaginary parts of the rotations of `w` by three angles satisfy a linear relation. -/
theorem sin_sub_mul_im_mul_exp (w : ℂ) (a b x : ℝ) :
    Real.sin (b - a) * (w * exp ((-x : ℝ) * I)).im =
      Real.sin (b - x) * (w * exp ((-a : ℝ) * I)).im +
        Real.sin (x - a) * (w * exp ((-b : ℝ) * I)).im := by
  simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    Real.sin_sub]
  ring

/-- If `w` is on or to the left of the lines through `exp (ia)` and `exp (ib)`, where `b < a + π`,
then it is on or to the left of the line through `exp (ix)` for `x ∈ [a, b]`. -/
theorem im_mul_exp_nonneg_of_mem_Icc {w : ℂ} {a b x : ℝ} (hab : b < a + π) (hx : x ∈ Set.Icc a b)
    (ha : 0 ≤ (w * exp ((-a : ℝ) * I)).im) (hb : 0 ≤ (w * exp ((-b : ℝ) * I)).im) :
    0 ≤ (w * exp ((-x : ℝ) * I)).im := by
  obtain ⟨hax, hxb⟩ := hx
  rcases hax.eq_or_lt with rfl | hax
  · exact ha
  refine nonneg_of_mul_nonneg_right (a := Real.sin (b - a)) ?_
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [sin_sub_mul_im_mul_exp]
  exact add_nonneg
    (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) ha)
    (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hb)

/-- Rotation by a further half turn changes the sign of the imaginary part. -/
theorem im_mul_exp_add_pi (w : ℂ) (x : ℝ) :
    (w * exp ((-(x + π) : ℝ) * I)).im = -(w * exp ((-x : ℝ) * I)).im := by
  simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    Real.sin_add_pi, Real.cos_add_pi]
  ring

end Complex
