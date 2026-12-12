/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.ImportanceSampling.SelfNormalized
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian importance sampling for the second moment

For target N(0,1), proposal N(0,4) and observable x², the likelihood ratio is
2 exp(−3x²/8). The self-normalized asymptotic variance is 164/(49√7), strictly below
the variance 2 of estimating the second moment by sampling directly from the target.
-/

public section

open Real ProbabilityTheory MeasureTheory TauCeti.Probability

open scoped ENNReal NNReal

namespace TauCeti.Examples

private theorem sqrt_four : √(4 : ℝ) = 2 :=
  (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)

private theorem gaussian_wide_weight (x : ℝ) :
    gaussianPDFReal 0 1 x = (2 * exp (-3 * x ^ 2 / 8)) * gaussianPDFReal 0 4 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_four]
  have h : -(x ^ 2) / 2 = -3 * x ^ 2 / 8 + -(x ^ 2) / (2 * 4) := by ring
  rw [h, exp_add]
  field_simp

private theorem gaussian_wide_squared_weight (x : ℝ) :
    (2 * exp (-3 * x ^ 2 / 8)) ^ 2 * gaussianPDFReal 0 4 x =
      (4 / √7) * gaussianPDFReal 0 (4 / 7) x := by
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_ofNat, sub_zero]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), sqrt_four]
  have h : -(x ^ 2) / (2 * (4 / 7)) =
      (-3 * x ^ 2 / 8 + -3 * x ^ 2 / 8) + -(x ^ 2) / (2 * 4) := by ring
  rw [h, exp_add, exp_add]
  field_simp
  ring

private noncomputable def weight (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * exp (-3 * x ^ 2 / 8))

private theorem weight_eq : weight = fun x ↦ ENNReal.ofReal (2 * exp (-3 * x ^ 2 / 8)) := rfl

private theorem weight_m : Measurable weight := by rw [weight_eq]; fun_prop

private theorem gaussian_wide_rnDeriv_weight :
    (gaussianReal 0 1).rnDeriv (gaussianReal 0 4) =ᵐ[gaussianReal 0 4] weight := by
  have hq := gaussianReal_absolutelyContinuous 0 (by norm_num : (4 : NNReal) ≠ 0)
  have hp := gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : NNReal) ≠ 0)
  filter_upwards [Measure.rnDeriv_eq_div hp hq, hq.ae_le (rnDeriv_gaussianReal 0 1),
    hq.ae_le (rnDeriv_gaussianReal 0 4)] with x he hp hq'
  rw [he, hp, hq']
  simp only [gaussianPDF_def, weight_eq]
  rw [gaussian_wide_weight, ENNReal.ofReal_mul (by positivity)]
  have hpos := gaussianPDFReal_pos 0 4 x (by norm_num)
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- The likelihood ratio of the unit target against the proposal of variance four. -/
theorem gaussian_wide_rnDeriv :
    (gaussianReal 0 1).rnDeriv (gaussianReal 0 4) =ᵐ[gaussianReal 0 4]
      fun x ↦ ENNReal.ofReal (2 * exp (-3 * x ^ 2 / 8)) := by
  simpa only [weight_eq] using gaussian_wide_rnDeriv_weight

private theorem weighted_pdf (x : ℝ) :
    weight x ^ 2 * gaussianPDF 0 4 x = ENNReal.ofReal (4 / √7) * gaussianPDF 0 (4 / 7) x := by
  simp only [weight_eq, gaussianPDF_def]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), gaussian_wide_squared_weight]

private theorem gauss_weighted_integral (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, weight x ^ 2 * g x ∂gaussianReal 0 4) =
      ENNReal.ofReal (4 / √7) * ∫⁻ x, g x ∂gaussianReal 0 (4 / 7) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (4 : NNReal) ≠ 0),
    gaussianReal_of_var_ne_zero _ (by norm_num : (4 / 7 : NNReal) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (show Measurable (fun x ↦ weight x ^ 2 * g x) from (weight_m.pow_const 2).mul hg),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (show Measurable (fun x ↦ gaussianPDF 0 (4 / 7) x * g x) from
      (measurable_gaussianPDF _ _).mul hg)]
  refine lintegral_congr fun x ↦ ?_
  rw [← mul_assoc, mul_comm (gaussianPDF 0 4 x), weighted_pdf, mul_assoc]

private theorem integrable_centered_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h₂ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (h₄ : Integrable (fun x : ℝ ↦ x ^ 4) μ) :
    Integrable (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) μ := by
  convert (h₄.sub (h₂.const_mul 2)).add (integrable_const 1) using 1
  ext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem centered_sq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (h₄ : Integrable (fun x : ℝ ↦ x ^ 4) μ) :
    (∫ x, (x ^ 2 - 1) ^ 2 ∂μ) = (∫ x, x ^ 4 ∂μ) - 2 * (∫ x, x ^ 2 ∂μ) + 1 := by
  have alg (x : ℝ) : (x ^ 2 - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by ring
  simp_rw [alg]
  have hi : Integrable (fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2) μ := h₄.sub (h₂.const_mul 2)
  rw [integral_add hi (integrable_const 1), integral_sub h₄
    (h₂.const_mul 2), integral_const_mul, integral_const, probReal_univ, one_smul]

private theorem gauss_snis_of_moments (hmean : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1)
    (hm : (∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 (4 / 7)) = 41 / 49) :
    snisAsymptoticVariance (gaussianReal 0 1) (gaussianReal 0 4) (fun x ↦ x ^ 2) =
      ENNReal.ofReal (164 / (49 * √7)) := by
  rw [snisAsymptoticVariance_def, hmean]
  calc
    _ = ∫⁻ x, weight x ^ 2 * ‖x ^ 2 - 1‖ₑ ^ 2 ∂gaussianReal 0 4 := by
      apply lintegral_congr_ae
      filter_upwards [gaussian_wide_rnDeriv_weight] with x hx using by rw [hx]
    _ = _ := by
      rw [gauss_weighted_integral _ (by fun_prop)]
      have hnorm (x : ℝ) : ‖x ^ 2 - 1‖ₑ ^ 2 = ENNReal.ofReal ((x ^ 2 - 1) ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm]
      have hint := integrable_centered_sq (integrable_pow_gaussianReal 0 (4 / 7) 2)
        (integrable_pow_gaussianReal 0 (4 / 7) 4)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _), hm,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private theorem centered_sq_gaussian (v : ℝ≥0) :
    (∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 - 2 * v + 1 := by
  have h4 : (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    simpa using integral_sub_pow_four_gaussianReal 0 v
  rw [centered_sq_integral (integrable_pow_gaussianReal 0 v 2)
    (integrable_pow_gaussianReal 0 v 4), integral_sq_gaussianReal, h4]
  ring

/-- For target N(0,1), proposal N(0,4) and observable x², the self-normalized
asymptotic variance is 164/(49√7), strictly below the plain variance 2. -/
theorem gaussian_wide_snis_variance :
    snisAsymptoticVariance (gaussianReal 0 1) (gaussianReal 0 4) (fun x ↦ x ^ 2) =
        ENNReal.ofReal (164 / (49 * √7)) ∧
      variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 2 ∧
      ENNReal.ofReal (164 / (49 * √7)) <
        ENNReal.ofReal (variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1)) := by
  have hmean : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by simp [integral_sq_gaussianReal]
  constructor
  · apply gauss_snis_of_moments hmean
    rw [centered_sq_gaussian]
    norm_num
  · have hplain : variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 2 := by
      rw [variance_eq_integral (by fun_prop), hmean, centered_sq_gaussian]
      norm_num
    refine ⟨hplain, ?_⟩
    rw [hplain]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]

end TauCeti.Examples
