/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Sin.Moment

/-!
# Fourier series of the absolute value of sine

The function `x ↦ |sin x|` has period `π`. Its constant Fourier coefficient is `2 / π` and
its cosine series is absolutely convergent at every real angle. Pointwise inversion uses
`AddCircle.hasSum_fourier_series_apply_of_summable` once the coefficients are shown summable.

The expansion appears in G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*,
Part VI, Problem 34, and is used in C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*,
Integers 11A (2011), Lemma 3.
-/

public section

open Complex Filter MeasureTheory Set TauCeti
open scoped Real

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

/-- The absolute value of sine, viewed as complex-valued, has period `π`. -/
theorem TauCeti.periodic_ofReal_abs_sin :
    Function.Periodic (fun x : ℝ ↦ (↑|Real.sin x| : ℂ)) π := fun x ↦ by
  simp [Real.sin_add_pi]

/-- The Fourier coefficient of the absolute value of sine on the circle of period `π`. -/
@[simp]
theorem Int.fourierCoeff_abs_sin (k : ℤ) :
    AddCircle.fourierCoeff (T := π) periodic_ofReal_abs_sin.lift k =
      ((2 / (π * (1 - 4 * (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
  let ν : ℂ := -2 * k
  let c : ℂ := ν * I
  have hc : c ^ 2 = -ν ^ 2 := by simp [c, mul_pow, I_sq]
  have hpi : cexp (c * π) = 1 := by
    convert exp_int_mul_two_pi_mul_I (-k) using 2
    push_cast
    dsimp [c, ν]
    ring
  have hg (x : ℝ) := hasDerivAt_exp_mul_ofReal c x
  have hg₁ (x : ℝ) : HasDerivAt (fun y : ℝ ↦ c * cexp (c * y))
      (-ν ^ 2 * cexp (c * x)) x :=
    ((hg x).const_mul c).congr_deriv (by rw [← hc, pow_two]; exact (mul_assoc c c _).symm)
  have h := ν.one_sub_sq_mul_integral_sin_mul hg hg₁
  rw [hpi, ofReal_zero, mul_zero, exp_zero] at h
  have hne : 1 - ν ^ 2 ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    norm_num at h
  have hinterval :
      AddCircle.fourierCoeff (T := π) periodic_ofReal_abs_sin.lift k =
        AddCircle.fourierCoeffOn Real.pi_pos (fun x : ℝ ↦ (↑|Real.sin x| : ℂ)) k := by
    simpa only [zero_add, Function.Periodic.lift_coe] using
      fourierCoeff_eq_fourierCoeffOn 0 periodic_ofReal_abs_sin.lift k
  rw [hinterval, AddCircle.fourierCoeffOn_eq_integral, sub_zero, real_smul]
  have hfun : (∫ x in (0 : ℝ)..π, AddCircle.fourier (-k) (x : AddCircle π) •
      (↑|Real.sin x| : ℂ)) = ∫ x in (0 : ℝ)..π, (Real.sin x : ℂ) * cexp (c * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hx
    rw [smul_eq_mul, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx), mul_comm,
      AddCircle.fourier_coe_apply]
    congr 2
    push_cast
    dsimp [c, ν]
    field_simp
  rw [hfun]
  push_cast [-ofReal_sin]
  have hν : ν ^ 2 = 4 * (k : ℂ) ^ 2 := by
    dsimp [ν]
    ring
  rw [← hν]
  rw [eq_div_iff (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hne)]
  calc
    _ = (1 - ν ^ 2) * ∫ x in (0 : ℝ)..π, (Real.sin x : ℂ) * cexp (c * x) := by field_simp
    _ = _ := by norm_num at h ⊢; exact h

namespace Real

/-- The cosine series with coefficients `1 / (4m² - 1)` at frequencies `2m` sums to
`1 / 2 - π / 4 * |sin x|`. The first term is `cos (2 * x) / 3`. -/
theorem hasSum_cos_two_mul_div_four_mul_sq_sub_one (x : ℝ) :
    HasSum (fun m : ℕ ↦ cos (2 * (m + 1 : ℝ) * x) / (4 * (m + 1 : ℝ) ^ 2 - 1))
      (1 / 2 - π / 4 * |sin x|) := by
  have hcont : Continuous fun y : ℝ ↦ (↑|sin y| : ℂ) := by fun_prop
  let f : C(AddCircle π, ℂ) := ⟨periodic_ofReal_abs_sin.lift, continuous_coinduced_dom.2 hcont⟩
  have hf (y : ℝ) : f (y : AddCircle π) = (↑|sin y| : ℂ) := by
    rw [ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  have hcoeff (k : ℤ) :
      AddCircle.fourierCoeff f k = ((2 / (π * (1 - 4 * (k : ℝ) ^ 2)) : ℝ) : ℂ) := by
    rw [ContinuousMap.coe_mk]
    exact k.fourierCoeff_abs_sin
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
    have harg : 2 * π * (k : ℝ) * x / π = 2 * k * x := by field_simp
    simp only [hcoeff, smul_eq_mul, fourier_coe_apply_eq_cos_add_sin, harg, reCLM_apply, mul_re,
      add_re, ofReal_re, ofReal_im, I_re, zero_mul, mul_zero, sub_zero, add_zero]
  -- Pair opposite frequencies and remove the constant term.
  have hpair := (hasSum_nat_add_iff' 1).mpr hseries.nat_add_neg
  convert (hpair.mul_left (-π / 4)) using 1
  · ext m
    push_cast
    rw [neg_sq, ← cos_neg (2 * (-(m + 1) : ℝ) * x)]
    rw [← neg_sub (4 * (m + 1 : ℝ) ^ 2) 1, mul_neg, div_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [pi_ne_zero]
    ring
  · simp
    field_simp
    ring

end Real
