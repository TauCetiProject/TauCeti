/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Relative entropy in terms of two densities

For densities `p` and `q` of finite measures relative to a common reference measure, the
integrand for relative entropy is `p log (p / q) - p + q` if `p` vanishes almost everywhere
on the zero set of `q`. The nonnegative integral retains the value infinity when the
log-likelihood ratio is not integrable against the first measure. If `q` has infinite
mass and `p` still has finite mass, this integral always diverges.
This last case arises for Poisson intensities on unbounded windows.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {p q : S → ℝ≥0}

/-- The relative entropy of two finite measures with densities `p` and `q` against a common
measure. The absolute continuity condition allows both densities to vanish together. -/
theorem klDiv_withDensity_withDensity (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hac : ∀ᵐ u ∂μ, q u = 0 → p u = 0)
    (hp' : ∫⁻ u, p u ∂μ ≠ ∞) (hq' : ∫⁻ u, q u ∂μ ≠ ∞) :
    klDiv (μ.withDensity fun u ↦ (p u : ℝ≥0∞)) (μ.withDensity fun u ↦ (q u : ℝ≥0∞)) =
      ∫⁻ u, ENNReal.ofReal ((p u : ℝ) * Real.log ((p u : ℝ) / q u) - p u + q u) ∂μ := by
  let P := μ.withDensity fun u ↦ (p u : ℝ≥0∞)
  let Q := μ.withDensity fun u ↦ (q u : ℝ≥0∞)
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity hp'
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity hq'
  let r := fun u ↦ ((p u / q u : ℝ≥0) : ℝ≥0∞)
  have hr : AEMeasurable r μ := (hp.div hq).coe_nnreal_ennreal
  have heq : Q.withDensity r = P := by
    rw [← withDensity_mul₀ hq.coe_nnreal_ennreal hr]
    refine withDensity_congr_ae ?_
    filter_upwards [hac] with u hu
    by_cases h : q u = 0
    · simp [h, hu h]
    · simp only [Pi.mul_apply, r, ← ENNReal.coe_mul, mul_div_cancel₀ _ h]
  have hPQ : P ≪ Q := heq ▸ withDensity_absolutelyContinuous Q r
  have hd := Measure.rnDeriv_withDensity₀ Q (hr.mono_ac (withDensity_absolutelyContinuous _ _))
  rw [heq] at hd
  rw [klDiv_eq_lintegral_klFun_of_ac hPQ]
  calc
    _ = ∫⁻ u, ENNReal.ofReal (klFun (r u).toReal) ∂Q :=
      lintegral_congr_ae (hd.fun_comp fun a ↦ ENNReal.ofReal (klFun a.toReal))
    _ = _ := by
      have hm : AEMeasurable (fun u ↦ ENNReal.ofReal (klFun (r u).toReal)) μ :=
        (measurable_klFun.comp_aemeasurable hr.ennreal_toReal).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul₀ hq.coe_nnreal_ennreal hm]
      refine lintegral_congr_ae ?_
      filter_upwards [hac] with u hu
      by_cases h : q u = 0
      · simp [h, hu h]
      have hn : (q u : ℝ) ≠ 0 := by exact_mod_cast h
      simp only [Pi.mul_apply, r, ENNReal.coe_toReal, NNReal.coe_div]
      rw [ENNReal.coe_nnreal_eq (q u), ← ENNReal.ofReal_mul (q u).coe_nonneg,
        mul_klFun_div hn, Real.mul_log_div _ hn]

/-- The integral of the relative entropy integrand diverges when the reference density
has infinite mass and the first density has finite mass. No positivity assumption is needed. -/
theorem lintegral_ofReal_mul_log_div_sub_add_eq_top (hp : AEMeasurable p μ)
    (hp' : ∫⁻ u, p u ∂μ ≠ ∞) (hq' : ∫⁻ u, q u ∂μ = ∞) :
    ∫⁻ u, ENNReal.ofReal ((p u : ℝ) * Real.log ((p u : ℝ) / q u) - p u + q u) ∂μ = ∞ := by
  let D := fun u ↦ ENNReal.ofReal ((p u : ℝ) * Real.log ((p u : ℝ) / q u) - p u + q u)
  -- The tangent at 1/2 gives q ≤ 2 (p + D), since log 2 ≤ 1.
  have hbound (u : S) : (q u : ℝ≥0∞) ≤ 2 * ((p u : ℝ≥0∞) + D u) := by
    by_cases h : q u = 0
    · simp [h]
    have hn : (q u : ℝ) ≠ 0 := by exact_mod_cast h
    have hratio := div_nonneg (p u).coe_nonneg (q u).coe_nonneg
    have hy := mul_le_mul_of_nonneg_left
      (mul_sub_exp_sub_one_le_klFun hratio (-Real.log 2)) (q u).coe_nonneg
    rw [Real.exp_neg, Real.exp_log (by norm_num), mul_klFun_div hn, ← Real.mul_log_div _ hn,
      mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn] at hy
    rw [ENNReal.coe_nnreal_eq (q u), ENNReal.coe_nnreal_eq (p u)]
    refine le_trans ?_ (mul_le_mul_right ENNReal.ofReal_add_le (2 : ℝ≥0∞))
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
      (p u).coe_nonneg]
  have hle := lintegral_mono (μ := μ) hbound
  rw [hq', lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_add_left' hp.coe_nnreal_ennreal] at hle
  by_contra hfin
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨hp', hfin⟩)
    (top_unique hle)

end TauCeti
