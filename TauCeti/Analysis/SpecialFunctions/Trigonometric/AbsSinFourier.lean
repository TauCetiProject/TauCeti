/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier series of the absolute value of sine

The function `x ↦ |sin x|` has period `π`. Its constant Fourier coefficient is `2 / π` and
its cosine series is absolutely convergent at every real angle. This expansion is used in
C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11A (2011), Lemma 3.
-/

public section

open Complex Filter MeasureTheory Set
open intervalIntegral (integral_eq_sub_of_hasDerivAt)
open scoped Real

namespace Real

/-- The Fourier coefficient of the absolute value of sine over one period. -/
theorem fourierCoeffOn_abs_sin (k : ℤ) :
    AddCircle.fourierCoeffOn (a := 0) (b := π) pi_pos (fun x : ℝ ↦ (↑|sin x| : ℂ)) k =
      ((2 / (π * (1 - 4 * (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
  let c : ℂ := -2 * k * I
  have hc : c ^ 2 + 1 = 1 - 4 * (k : ℂ) ^ 2 := by
    dsimp [c]
    rw [mul_pow, I_sq]
    ring
  have hpi : cexp (c * π) = 1 := by
    convert exp_int_mul_two_pi_mul_I (-k) using 2
    push_cast
    dsimp [c]
    ring
  -- Differentiate an antiderivative with the factor `c ^ 2 + 1` left in the integrand.
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ cexp (c * y) * (c * Complex.sin y - Complex.cos y))
        ((c ^ 2 + 1) * (cexp (c * x) * Complex.sin x)) x := by
    have hexp := ((hasDerivAt_id (x : ℂ)).const_mul c).cexp
    have hsin := (Complex.hasDerivAt_sin x).const_mul c
    have hcos := Complex.hasDerivAt_cos x
    refine (hexp.mul (hsin.sub hcos)).comp_ofReal.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ cexp (c * x) * Complex.sin x) volume 0 π := by
    exact Continuous.intervalIntegrable (by fun_prop) ..
  have h := integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) (hint.const_mul (c ^ 2 + 1))
  rw [intervalIntegral.integral_const_mul, hpi, hc, ← ofReal_sin π, ← ofReal_cos π] at h
  norm_num at h
  have hne : 1 - 4 * (k : ℂ) ^ 2 ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    norm_num at h
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, real_smul]
  have hfun : (∫ x in (0 : ℝ)..π, AddCircle.fourier (-k) (x : AddCircle π) • (↑|sin x| : ℂ)) =
      ∫ x in (0 : ℝ)..π, cexp (c * x) * Complex.sin x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le pi_pos.le] at hx
    rw [smul_eq_mul, abs_of_nonneg (sin_nonneg_of_mem_Icc hx), ofReal_sin,
      AddCircle.fourier_coe_apply]
    congr 2
    push_cast
    dsimp [c]
    field_simp
  rw [hfun]
  push_cast
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  rw [eq_div_iff (mul_ne_zero hπ hne)]
  calc _ = (1 - 4 * (k : ℂ) ^ 2) * ∫ x in (0 : ℝ)..π, cexp (c * x) * Complex.sin x := by
        field_simp
    _ = _ := h

/-- The cosine series for the absolute value of sine, with the constant term moved to the
right-hand side and the coefficients divided by `4 / π`. The summation starts at frequency
`2`, so the index `m = 0` corresponds to `cos (2 * x) / 3`. -/
theorem hasSum_cos_two_mul_div_four_mul_sq_sub_one (x : ℝ) :
    HasSum (fun m : ℕ ↦ cos (2 * (m + 1 : ℝ) * x) / (4 * (m + 1 : ℝ) ^ 2 - 1))
      (1 / 2 - π / 4 * |sin x|) := by
  have hper : Function.Periodic (fun y : ℝ ↦ (↑|sin y| : ℂ)) π := fun y ↦ by
    simp [sin_add_pi]
  have hcont : Continuous fun y : ℝ ↦ (↑|sin y| : ℂ) := by fun_prop
  let f : C(AddCircle π, ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.2 hcont⟩
  have hf (y : ℝ) : f (y : AddCircle π) = (↑|sin y| : ℂ) := hper.lift_coe y
  let : Fact (0 < π) := ⟨pi_pos⟩
  have hcoeff (k : ℤ) :
      AddCircle.fourierCoeff f k = ((2 / (π * (1 - 4 * (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
    rw [← fourierCoeffOn_abs_sin, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,
      AddCircle.fourierCoeffOn_eq_integral, sub_zero, zero_add]
    simp_rw [hf]
  -- The coefficients away from zero are bounded in norm by `(2 / π) / k ^ 2`.
  have hs : Summable (AddCircle.fourierCoeff f) := by
    refine ((summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left (2 / π))
      |>.of_norm_bounded_eventually ?_
    filter_upwards [eventually_cofinite_ne 0] with k hk
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hk₂ : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
    rw [hcoeff, norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_mul, abs_of_pos pi_pos, abs_of_nonpos (by linarith : 1 - 4 * (k : ℝ) ^ 2 ≤ 0),
      mul_one_div, div_div]
    gcongr
    nlinarith
  have h := reCLM.hasSum (AddCircle.hasSum_fourier_series_apply_of_summable hs (x : AddCircle π))
  rw [hf, reCLM_apply, ofReal_re] at h
  have hseries :
      HasSum (fun k : ℤ ↦ 2 / (π * (1 - 4 * (k : ℝ) ^ 2)) * cos (2 * k * x)) |sin x| := by
    refine h.congr_fun fun k ↦ ?_
    simp only [hcoeff, smul_eq_mul, AddCircle.fourier_coe_apply, reCLM_apply, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero]
    have harg : 2 * (π : ℂ) * I * k * x / π = (↑(2 * (k : ℝ) * x) : ℂ) * I := by
      push_cast
      field_simp
    rw [harg, exp_ofReal_mul_I_re]
  -- Pair opposite frequencies and remove the constant term.
  have hpair := (hasSum_nat_add_iff' 1).mpr hseries.nat_add_neg
  convert (hpair.mul_left (-π / 4)) using 1
  · ext m
    push_cast
    rw [neg_sq, ← cos_neg (2 * (-(m + 1) : ℝ) * x)]
    have hpos : 0 < 4 * (m + 1 : ℝ) ^ 2 - 1 := by
      nlinarith [sq_nonneg (m : ℝ), m.cast_nonneg (α := ℝ)]
    have hden : 1 - 4 * (m + 1 : ℝ) ^ 2 = -(4 * (m + 1 : ℝ) ^ 2 - 1) := by ring
    rw [hden, mul_neg, div_neg]
    field_simp [hpos.ne']
    ring
  · simp
    field_simp
    ring

end Real
