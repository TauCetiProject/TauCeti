/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Reciprocals of additive-character differences

For `e(t) = exp(2πit)` and `0 < t < 1`, the reciprocal `(1 - e(t))⁻¹` has real part
`1/2` and imaginary part `cot (π t)/2`. This file records that identity, the norms of
the two endpoint coefficients `q(t)` and `1 - q(t)`, and the distance between two such
reciprocals. These identities supply the coefficients and variation in summation by
parts for the sharp Kusmin–Landau inequality.
-/

public section

noncomputable section

open Complex

namespace TauCeti

/-- For `0 < t < 1`, the reciprocal of `1 - e(t)` has real part `1/2` and
imaginary part `cot (π t)/2`. -/
theorem inv_one_sub_expTwoPiI {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (1 - expTwoPiI t)⁻¹ = 1 / 2 + (Real.cot (Real.pi * t) : ℂ) * I / 2 := by
  have hs : Real.sin (Real.pi * t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have he : 1 - expTwoPiI t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_sub_rev, norm_expTwoPiI_sub_one]
    positivity
  have hc := Complex.cot_pi_eq_exp_ratio (t : ℂ)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cot, ← expTwoPiI_def] at hc
  field_simp [he] at hc ⊢
  linear_combination -hc

/-- For `0 < t < 1`, the norm of the reciprocal of `1 - e(t)` is `1/(2 sin (π t))`. -/
theorem norm_inv_one_sub_expTwoPiI {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ‖(1 - expTwoPiI t)⁻¹‖ = 1 / (2 * Real.sin (Real.pi * t)) := by
  rw [norm_inv, norm_sub_rev, norm_expTwoPiI_sub_one, abs_of_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])), one_div]

/-- For `0 < t < 1`, subtracting the reciprocal of `1 - e(t)` from `1`
has the same norm `1/(2 sin (π t))` as the reciprocal itself. -/
theorem norm_one_sub_inv_one_sub_expTwoPiI {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ‖1 - (1 - expTwoPiI t)⁻¹‖ = 1 / (2 * Real.sin (Real.pi * t)) := by
  have he : 1 - expTwoPiI t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_sub_rev, norm_expTwoPiI_sub_one]
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
      (mul_lt_of_lt_one_right Real.pi_pos ht1)
    positivity
  calc
    ‖1 - (1 - expTwoPiI t)⁻¹‖ = ‖-expTwoPiI t * (1 - expTwoPiI t)⁻¹‖ := by
      congr 1
      field_simp
      ring
    _ = ‖(1 - expTwoPiI t)⁻¹‖ := by simp
    _ = _ := norm_inv_one_sub_expTwoPiI ht ht1

/-- For `s, t ∈ (0, 1)`, the distance between the reciprocals of `1 - e(s)` and
`1 - e(t)` is half the absolute difference of their cotangents. -/
theorem norm_inv_one_sub_expTwoPiI_sub_inv_one_sub_expTwoPiI {s t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (ht1 : t < 1) :
    ‖(1 - expTwoPiI s)⁻¹ - (1 - expTwoPiI t)⁻¹‖ =
      |Real.cot (Real.pi * s) - Real.cot (Real.pi * t)| / 2 := by
  rw [inv_one_sub_expTwoPiI hs hs1, inv_one_sub_expTwoPiI ht ht1]
  have h : (1 / 2 + (Real.cot (Real.pi * s) : ℂ) * I / 2) -
      (1 / 2 + (Real.cot (Real.pi * t) : ℂ) * I / 2) =
      ((Real.cot (Real.pi * s) - Real.cot (Real.pi * t) : ℝ) : ℂ) * I / 2 := by
    push_cast
    ring
  rw [h, norm_div, norm_mul]
  simp only [norm_real, Real.norm_eq_abs, norm_I, mul_one, norm_ofNat]

end TauCeti
