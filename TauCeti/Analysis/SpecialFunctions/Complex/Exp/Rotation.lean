/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real and imaginary parts of rotated complex numbers

For a real angle `x`, the sign of `Im (w · exp (-ix))` tells on which side of the line through `0`
and `exp (ix)`, directed towards `exp (ix)`, the complex number `w` lies: it is positive to the left
of the line and negative to the right.

For `w ≠ 0` and a real `r > 0`, the real part of `w exp (-i r φ)` is a sinusoid in the
direction `φ`, with period `2 π / r`. Its zeros are simple, and it changes sign under
`φ ↦ φ + π / r`. Hence an open arc of directions on which it is positive has length at most
`π / r`, and an open arc containing a direction where it is not positive also contains one where it
is negative. The sign at `φ` decides whether `exp (w z^(-r))` grows or decays as `z → 0` along the
ray `arg z = φ`, which governs the flatness of the exponentials of an irregular singular point.

## Main results

* `Complex.sin_sub_mul_im_mul_exp`: the linear relation between the imaginary parts of the rotations
  of `w` by three angles.
* `Complex.im_mul_exp_nonneg_of_mem_Icc`: a number on or to the left of the lines at angles `a` and
  `b`, where `b < a + π`, is on or to the left of every line at an angle in `[a, b]`.
* `Complex.im_mul_exp_add_pi`: rotation by a further half turn changes the sign.
* `Complex.exp_I_mul_add_pi`: shifting the argument of `exp (I * z)` by `π` negates it.
* `Complex.exp_I_mul_add_pi_div_two`: shifting the argument of `exp (I * z)` by `π / 2` multiplies
  it by `I`.
* `Complex.exp_two_I_mul_add_pi`: shifting the argument of `exp (2 * I * z)` by `π` leaves it
  unchanged.
* `Complex.exp_two_I_mul_add_pi_div_two`: shifting the argument of `exp (2 * I * z)` by `π / 2`
  negates it.
* `Complex.exists_mem_Ioo_re_mul_exp_neg`: near a direction where `re (w exp (-i r φ))` is not
  positive there is one where it is negative.
* `Complex.sub_le_pi_div_of_forall_re_mul_exp_pos`: an open arc on which `re (w exp (-i r φ))` is
  positive has length at most `π / r`.
-/

public section

open Set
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

/-- Shifting the argument of `exp (I * z)` by `π` negates the exponential. -/
@[simp]
theorem exp_I_mul_add_pi (z : ℂ) :
    exp (I * (z + π)) = -exp (I * z) := by
  rw [show I * (z + π) = I * z + π * I by ring, exp_add_pi_mul_I]

/-- Shifting the argument of `exp (I * z)` by `π / 2` multiplies the exponential by `I`. -/
@[simp]
theorem exp_I_mul_add_pi_div_two (z : ℂ) :
    exp (I * (z + π / 2)) = I * exp (I * z) := by
  rw [show I * (z + π / 2) = I * z + π / 2 * I by ring, exp_add, exp_pi_div_two_mul_I, mul_comm]

/-- Shifting the argument of `exp (2 * I * z)` by `π` leaves the exponential unchanged. -/
@[simp]
theorem exp_two_I_mul_add_pi (z : ℂ) :
    exp (2 * I * (z + π)) = exp (2 * I * z) := by
  rw [show 2 * I * (z + π) = 2 * I * z + 2 * π * I by ring]
  exact exp_periodic _

/-- Shifting the argument of `exp (2 * I * z)` by `π / 2` negates the exponential. -/
@[simp]
theorem exp_two_I_mul_add_pi_div_two (z : ℂ) :
    exp (2 * I * (z + π / 2)) = -exp (2 * I * z) := by
  rw [show 2 * I * (z + π / 2) = 2 * I * z + π * I by ring, exp_add_pi_mul_I]

variable {r : ℝ} {w : ℂ} {a b : ℝ}

/-- The zeros of `φ ↦ re (w exp (-i r φ))` are simple: near a direction where it is not positive
there is one where it is negative. -/
theorem exists_mem_Ioo_re_mul_exp_neg (hr : r ≠ 0) (hw : w ≠ 0) {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Ioo a b) (h : (w * exp (-(r * φ₀ * I))).re ≤ 0) :
    ∃ φ ∈ Ioo a b, (w * exp (-(r * φ * I))).re < 0 := by
  by_contra! hpos
  -- otherwise `φ₀` is a local minimum with value `0`, where the real and imaginary parts vanish
  have hmin : IsLocalMin (fun φ : ℝ ↦ (w * exp (-(r * φ * I))).re) φ₀ := by
    filter_upwards [Ioo_mem_nhds hφ₀.1 hφ₀.2] with φ hφ using h.trans (hpos φ hφ)
  have hd : HasDerivAt (fun φ : ℝ ↦ (w * exp (-(r * φ * I))).re)
      (w * (exp (-(r * φ₀ * I)) * (-(r * I)))).re φ₀ := by
    have h₁ : HasDerivAt (fun z : ℂ ↦ w * exp (-(r * z * I)))
        (w * (exp (-(r * φ₀ * I)) * (-(r * I)))) (φ₀ : ℂ) := by
      convert ((((hasDerivAt_id' (φ₀ : ℂ)).const_mul (r : ℂ)).mul_const I).fun_neg.cexp).const_mul
        w using 1
      simp
    exact h₁.real_of_complex
  have him := hmin.hasDerivAt_eq_zero hd
  have hrw : w * (exp (-(r * φ₀ * I)) * (-(r * I))) =
      r * (-(w * exp (-(r * φ₀ * I))) * I) := by ring
  rw [hrw, re_ofReal_mul, mul_I_re, neg_im, neg_neg] at him
  exact mul_ne_zero hw (exp_ne_zero _) (Complex.ext (h.antisymm (hpos φ₀ hφ₀))
    ((mul_eq_zero.1 him).resolve_left hr))

/-- An open arc on which `re (w exp (-i r φ))` is positive has length at most `π / r`: this real
part changes sign under `φ ↦ φ + π / r`. -/
theorem sub_le_pi_div_of_forall_re_mul_exp_pos (hr : 0 < r)
    (h : ∀ φ ∈ Ioo a b, 0 < (w * exp (-(r * φ * I))).re) : b - a ≤ π / r := by
  by_contra! hab
  have hpi : 0 < π / r := div_pos Real.pi_pos hr
  have h₁ := h ((a + b - π / r) / 2) ⟨by linarith, by linarith⟩
  have h₂ := h ((a + b - π / r) / 2 + π / r) ⟨by linarith, by linarith⟩
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [show -(r * (((a + b - π / r) / 2 + π / r : ℝ) : ℂ) * I) =
    -(r * (((a + b - π / r) / 2 : ℝ) : ℂ) * I) - π * I by push_cast; field_simp; ring,
    exp_sub_pi_mul_I, mul_neg, neg_re] at h₂
  linarith

end Complex
