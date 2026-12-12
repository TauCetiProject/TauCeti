/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Ordinary Gaussian importance sampling for the mean

For the standard normal target and a centered Gaussian proposal of variance v > 0, the
importance-weighted identity is square-integrable exactly when v > 1/2. Its variance is
minimized at v = 2. See Art B. Owen, *Monte Carlo theory, methods and examples*, Example 9.1.
-/

public section

open Real ProbabilityTheory MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Examples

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
    (fun x ↦ isWeight (gaussianReal 0 1) (gaussianReal 0 v) x)
      =ᵐ[gaussianReal 0 v] W v := by
  have hq := gaussianReal_absolutelyContinuous 0 hv
  have hp := gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  filter_upwards [Measure.rnDeriv_eq_div hp hq, hq.ae_le (rnDeriv_gaussianReal 0 1),
    hq.ae_le (rnDeriv_gaussianReal 0 v)] with x he hp hq'
  rw [isWeight_def, he, hp, hq', ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    pdf_weight hv]
  exact mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 v x hv).ne'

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

private theorem integrable_kernel_iff (b : ℝ) :
    (Integrable fun x : ℝ ↦ x ^ 2 * exp (-b * x ^ 2)) ↔ 0 < b := by
  constructor
  · intro h
    by_contra! hb
    have hpoly : IntegrableOn (fun x : ℝ ↦ x ^ (2 : ℝ)) (Ioi 1) := by
      apply h.integrableOn.mono' (by fun_prop)
      filter_upwards with x
      rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hb) (sq_nonneg _)))
    have := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hpoly
    norm_num at this
  · intro hb
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)

/-- For the identity integrand and a positive proposal variance, the ordinary importance
summand is square-integrable exactly above the variance threshold one half (Owen, Example 9.1). -/
theorem gaussian_ordinary_memLp_two_iff {v : ℝ≥0} (hv : v ≠ 0) :
    MemLp (fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x)
      2 (gaussianReal 0 v) ↔ (1 / 2 : ℝ) < v := by
  have h : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have he := (ae_weight hv).mono fun x hx ↦ congrArg (x * ·) hx
  rw [memLp_congr_ae he, memLp_two_iff_integrable_sq (by unfold W; fun_prop),
    gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, kernel hv]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) _, integrable_kernel_iff]
  rw [div_pos_iff_of_pos_right (by norm_num), sub_pos, inv_lt_iff_one_lt_mul₀ h]
  constructor <;> intro ha <;> linarith

private theorem support {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 1).withDensity (fun x ↦ ‖x‖ₑ) ≪ gaussianReal 0 v :=
  ((withDensity_absolutelyContinuous _ _).trans
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)).trans
      (gaussianReal_absolutelyContinuous' 0 hv)

private theorem weighted_mean {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x ∂gaussianReal 0 v = 0 := by
  rw [integral_mul_isWeight_of_withDensity_absolutelyContinuous (f := fun x : ℝ ↦ x)
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl)
    (support hv)]
  exact integral_id_gaussianReal

/-- Above the threshold, the variance of a single weighted draw equals Owen's expression,
written with proposal variance `v` and effective variance `(2 - v⁻¹)⁻¹`. -/
theorem gaussian_ordinary_variance {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x;
      gaussianReal 0 v] = √(v : ℝ) * √((2 - (v : ℝ)⁻¹)⁻¹) * (2 - (v : ℝ)⁻¹)⁻¹ := by
  have hvp : (0 : ℝ) < v := by linarith
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp hvp).ne'
  have ha : 0 < 2 - (v : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_iff_one_lt_mul₀ hvp]
    linarith
  let u : ℝ≥0 := ⟨(2 - (v : ℝ)⁻¹)⁻¹, (inv_pos.mpr ha).le⟩
  have hu : (0 : ℝ) < u := inv_pos.mpr ha
  have hu0 : u ≠ 0 := (NNReal.coe_pos.mp hu).ne'
  have hm : ∫ x, x * W v x ∂gaussianReal 0 v = 0 := by
    rw [← integral_congr_ae ((ae_weight hv0).mono fun x hx ↦ congrArg (x * ·) hx)]
    exact weighted_mean hv0
  have hu₂ : ∫ x, x ^ 2 ∂gaussianReal 0 u = (u : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 u
  have he (x : ℝ) : gaussianPDFReal 0 v x • (x * W v x) ^ 2 =
      (√(v : ℝ) * √(u : ℝ)) * (gaussianPDFReal 0 u x • x ^ 2) := by
    rw [smul_eq_mul, smul_eq_mul, kernel hv0]
    simp only [gaussianPDFReal, sub_zero, sqrt_mul (by positivity : 0 ≤ 2 * π)]
    have hexp : -(x ^ 2) / (2 * (u : ℝ)) = -((2 - (v : ℝ)⁻¹) / 2) * x ^ 2 := by
      change -(x ^ 2) / (2 * (2 - (v : ℝ)⁻¹)⁻¹) = _
      field_simp
    rw [hexp]
    field_simp
  rw [variance_congr ((ae_weight hv0).mono fun x hx ↦ congrArg (x * ·) hx),
    variance_eq_integral (by unfold W; fun_prop), hm]
  simp only [sub_zero]
  rw [integral_gaussianReal_eq_integral_smul hv0]
  simp_rw [he]
  rw [integral_const_mul, ← integral_gaussianReal_eq_integral_smul hu0, hu₂]
  rfl

/-- The target-side second moment for the identity equals the single-draw variance. -/
theorem gaussian_ordinary_integral_sq_mul_isWeight {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    ∫ x, x ^ 2 * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x ∂gaussianReal 0 1 =
      √(v : ℝ) * √((2 - (v : ℝ)⁻¹)⁻¹) * (2 - (v : ℝ)⁻¹)⁻¹ := by
  have hv0 : v ≠ 0 := (NNReal.coe_pos.mp (show 0 < (v : ℝ) by linarith)).ne'
  have hl := (gaussian_ordinary_memLp_two_iff hv0).mpr hv
  rw [← integral_mul_isWeight_sq (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
    (support hv0) hl,
    ← gaussian_ordinary_variance hv, variance_eq_integral hl.aemeasurable, weighted_mean hv0]
  simp

private theorem variance_sq {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x; gaussianReal 0 v] ^ 2 =
      (v : ℝ) ^ 4 / (2 * v - 1) ^ 3 := by
  have h : (0 : ℝ) < v := by linarith
  have ha : 0 < 2 - (v : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_iff_one_lt_mul₀ h]
    linarith
  rw [gaussian_ordinary_variance hv, mul_pow, mul_pow, sq_sqrt h.le, sq_sqrt (inv_pos.mpr ha).le]
  field_simp

/-- Using the target itself as proposal gives the plain Monte Carlo variance of one. -/
theorem gaussian_ordinary_variance_one :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 1) x;
      gaussianReal 0 1] = 1 := by
  rw [gaussian_ordinary_variance (v := 1) (by norm_num)]
  norm_num

/-- The variance at proposal variance two equals the square root of 16/27. -/
theorem gaussian_ordinary_variance_two :
    Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 2) x; gaussianReal 0 2] =
      √(16 / 27) := by
  have h := variance_sq (v := 2) (by norm_num)
  norm_num at h
  rw [← h, sqrt_sq (variance_nonneg _ _)]

/-- Among positive Gaussian proposal variances giving finite variance, two is optimal. -/
theorem gaussian_ordinary_variance_min {v : ℝ≥0} (hv : (1 / 2 : ℝ) < v) :
    √(16 / 27) ≤
      Var[fun x : ℝ ↦ x * isWeight (gaussianReal 0 1) (gaussianReal 0 v) x; gaussianReal 0 v] := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (variance_nonneg _ _)).mp
  have hden : 0 < 2 * (v : ℝ) - 1 := by linarith
  rw [sq_sqrt (by norm_num), variance_sq hv, le_div_iff₀ (pow_pos hden 3)]
  have hpoly : 0 ≤ ((v : ℝ) - 2) ^ 2 * ((27 * v - 10 : ℝ) ^ 2 + 8) := by positivity
  nlinarith only [hpoly]

end TauCeti.Examples
