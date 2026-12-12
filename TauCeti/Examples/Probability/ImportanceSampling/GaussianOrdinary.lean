/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments

/-!
# Ordinary Gaussian importance sampling for the mean

For the standard normal target and a centered Gaussian proposal of variance v > 0, the
importance-weighted identity is square-integrable exactly when v > 1/2. Among these
square-integrable weighted draws, v = 2 minimizes variance. See Art B. Owen,
*Monte Carlo theory, methods and examples*, Example 9.1 for the threshold and variance formula
and Exercise 9.7 for the optimum.
-/

public section

open Real ProbabilityTheory MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Examples.GaussianOrdinary

private noncomputable def W (v : ℝ≥0) (x : ℝ) :=
  √(v : ℝ) * exp (((v : ℝ)⁻¹ - 1) * x ^ 2 / 2)

private theorem pdf_weight {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 1 x = W v x * gaussianPDFReal 0 v x := by
  have _h : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [W, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    sqrt_mul (by positivity : 0 ≤ 2 * π)]
  have he : -(x ^ 2) / 2 = ((v : ℝ)⁻¹ - 1) * x ^ 2 / 2 + -(x ^ 2) / (2 * v) := by
    field_simp
    ring
  rw [he, exp_add]
  field_simp

private theorem ae_weight {v : ℝ≥0} (hv : v ≠ 0) :
    (fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x)
      =ᵐ[gaussianReal 0 v] fun x ↦ x * W v x := by
  filter_upwards [TauCeti.Probability.rnDeriv_gaussianReal_eq_div_gaussianPDF 0 0
    one_ne_zero hv] with x he
  rw [isWeight_def, he, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    pdf_weight hv, mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 v x hv).ne']

private theorem kernel {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x * (x * W v x) ^ 2 =
      (√(v : ℝ) / √(2 * π)) * (x ^ 2 * exp (-((2 - (v : ℝ)⁻¹) / 2) * x ^ 2)) := by
  have _h : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [W, gaussianPDFReal, sub_zero, sqrt_mul (by positivity : 0 ≤ 2 * π)]
  rw [mul_pow, mul_pow, ← exp_natCast_mul]
  have he : -((2 - (v : ℝ)⁻¹) / 2) * x ^ 2 =
      -(x ^ 2) / (2 * v) + 2 * (((v : ℝ)⁻¹ - 1) * x ^ 2 / 2) := by
    field_simp
    ring
  rw [he, exp_add]
  push_cast
  field_simp

private theorem pos_precision_iff {v : ℝ≥0} (h : (0 : ℝ) < v) :
    0 < 2 - (v : ℝ)⁻¹ ↔ (1 / 2 : ℝ) < v := by
  rw [sub_pos, inv_lt_iff_one_lt_mul₀ h]
  constructor <;> intro ha <;> linarith

/-- The weighted identity is square-integrable exactly above variance one half. -/
@[simp] theorem memLp_two_mul_isWeight_iff {v : ℝ≥0} (hv : v ≠ 0) :
    MemLp (fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x)
      2 (gaussianReal 0 v) ↔ (1 / 2 : ℝ) < v := by
  have h : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [memLp_congr_ae (ae_weight hv), memLp_two_iff_integrable_sq (by unfold W; fun_prop),
    TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  simp only [smul_eq_mul, kernel hv]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) _]
  simpa only [Real.rpow_two, sq_abs, show (-1 : ℝ) < 2 by norm_num, true_and,
    div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), pos_precision_iff h] using
    (TauCeti.integrable_abs_rpow_mul_exp_neg_mul_sq_iff (q := 2)
      (b := (2 - (v : ℝ)⁻¹) / 2))

private theorem support {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 1).withDensity (fun x ↦ ‖x‖ₑ) ≪ gaussianReal 0 v :=
  (withDensity_absolutelyContinuous _ _).trans
    (TauCeti.Probability.gaussianReal_absolutelyContinuous_gaussianReal 0 0 one_ne_zero hv)

private theorem weighted_mean {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x ∂gaussianReal 0 v = 0 := by
  rw [integral_mul_isWeight_of_withDensity_absolutelyContinuous (f := fun x : ℝ ↦ x)
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl)
    (support hv)]
  exact integral_id_gaussianReal

/-- Above the threshold, the variance of a single weighted draw equals Owen's expression,
written with proposal variance `v` and effective variance `(2 - v⁻¹)⁻¹`. -/
theorem variance_mul_isWeight {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x;
      gaussianReal 0 v] = √(v : ℝ) * √((2 - (v : ℝ)⁻¹)⁻¹) * (2 - (v : ℝ)⁻¹)⁻¹ := by
  have hvp : (0 : ℝ) < v := by linarith
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp hvp).ne'
  have ha := (pos_precision_iff hvp).mpr hv
  have hm : ∫ x, x * W v x ∂gaussianReal 0 v = 0 :=
    (integral_congr_ae (ae_weight hv0)).symm.trans (weighted_mean hv0)
  rw [variance_congr (ae_weight hv0), variance_eq_integral (by unfold W; fun_prop), hm]
  simp only [sub_zero]
  rw [integral_gaussianReal_eq_integral_smul hv0]
  simp only [smul_eq_mul, kernel hv0]
  rw [integral_const_mul]
  have hi := TauCeti.integral_pow_two_mul_mul_exp_neg_mul_sq ((2 - (v : ℝ)⁻¹) / 2) 1
  norm_num [Nat.factorial] at hi
  simp only [neg_mul]
  rw [hi, show π / ((2 - (v : ℝ)⁻¹) / 2) = 2 * π * (2 - (v : ℝ)⁻¹)⁻¹ by
    field_simp, sqrt_mul (by positivity : 0 ≤ 2 * π)]
  field_simp
  ring

/-- For v > 1/2, the target integral of x² times the importance weight has the same
closed form as the variance of a single weighted draw. -/
theorem integral_sq_mul_isWeight {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    ∫ x, x ^ 2 * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x ∂gaussianReal 0 1 =
      √(v : ℝ) * √((2 - (v : ℝ)⁻¹)⁻¹) * (2 - (v : ℝ)⁻¹)⁻¹ := by
  have hp : (0 : ℝ) < v := by linarith
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp hp).ne'
  have hl := (memLp_two_mul_isWeight_iff hv0).mpr hv
  have h := TauCeti.variance_mul_isWeight (f := fun x : ℝ ↦ x)
    measurable_id.aestronglyMeasurable (support hv0) hl
  rw [integral_id_gaussianReal, variance_mul_isWeight hv] at h
  simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using h.symm

private theorem variance_sq {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x; gaussianReal 0 v] ^ 2 =
      (v : ℝ) ^ 4 / (2 * v - 1) ^ 3 := by
  have h : (0 : ℝ) < v := by linarith
  have ha := (pos_precision_iff h).mpr hv
  rw [variance_mul_isWeight hv, mul_pow, mul_pow, sq_sqrt h.le, sq_sqrt (inv_pos.mpr ha).le]
  field_simp

/-- Using the target itself as proposal gives the plain Monte Carlo variance of one. -/
@[simp] theorem variance_mul_isWeight_one :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 1) x;
      gaussianReal 0 1] = 1 := by
  rw [variance_mul_isWeight (v := 1) (by norm_num)]
  norm_num

/-- The variance at proposal variance two equals the square root of 16/27. -/
@[simp] theorem variance_mul_isWeight_two :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 2) x; gaussianReal 0 2] =
      √(16 / 27) := by
  have h := variance_sq (v := 2) (by norm_num)
  norm_num at h
  rw [← h, sqrt_sq (variance_nonneg _ _)]

/-- Among positive Gaussian proposal variances giving finite variance, two is optimal. -/
theorem sqrt_le_variance_mul_isWeight {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    √(16 / 27) ≤
      Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x; gaussianReal 0 v] := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (variance_nonneg _ _)).mp
  have hden : 0 < 2 * (v : ℝ) - 1 := by linarith
  rw [sq_sqrt (by norm_num), variance_sq hv, le_div_iff₀ (pow_pos hden 3)]
  -- This product is 729 times the gap after clearing the denominator.
  have hpoly : 0 ≤ ((v : ℝ) - 2) ^ 2 * ((27 * v - 10 : ℝ) ^ 2 + 8) := by positivity
  nlinarith only [hpoly]

end TauCeti.Examples.GaussianOrdinary
