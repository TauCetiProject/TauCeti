/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Tsum

/-!
# Weighted product integrals and series of indicators

A bounded weight times a separated product has integrated norm at most the weight bound times
the product of the integrated norms of the two factors. For a series of kernels restricted to
measurable slices in the second factor, this bounds the error after removing a distinguished term.

The motivating use is the product-integration and summation step in
`New.Exchange.norm_poincare_period_sub_le` in
`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The integrated norm of a separated product times an a.e. bounded measurable weight is at most
the weight bound times the product of the integrated norms of the factors. -/
theorem integral_norm_mul_mul_prod_le {𝕜 X Y : Type*} [NormedRing 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {k : X → 𝕜} (hk : Integrable k μ) {g : Y → 𝕜}
    (hg : Integrable g ν) {F : X × Y → 𝕜}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {B : ℝ≥0}
    (hB : ∀ᵐ z ∂μ.prod ν, ‖F z‖ ≤ (B : ℝ)) :
    (∫ z, ‖F z * (k z.1 * g z.2)‖ ∂μ.prod ν) ≤
      (B : ℝ) * (∫ x, ‖k x‖ ∂μ) * ∫ y, ‖g y‖ ∂ν := by
  by_cases hν : SFinite ν
  swap
  · rw [Measure.prod_eq_zero_of_not_sfinite hν, integral_zero_measure]
    positivity
  have hK := hk.mul_prod hg
  have hP := hk.norm.mul_prod hg.norm
  have hM := hP.const_mul (B : ℝ)
  have hprod : (∫ z, ‖k z.1‖ * ‖g z.2‖ ∂μ.prod ν) =
      (∫ x, ‖k x‖ ∂μ) * ∫ y, ‖g y‖ ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hP.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ norm_nonneg (k x))
        hk.norm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ norm_nonneg (g y))
        hg.norm.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    rw [lintegral_prod_mul hk.norm.aemeasurable.ennreal_ofReal hg.norm.aemeasurable.ennreal_ofReal,
      ENNReal.toReal_mul]
  have hdom : ∀ᵐ z ∂μ.prod ν, ‖F z * (k z.1 * g z.2)‖ ≤ (B : ℝ) * (‖k z.1‖ * ‖g z.2‖) := by
    filter_upwards [hB] with z hz
    exact (norm_mul_le _ _).trans (mul_le_mul hz (norm_mul_le _ _) (norm_nonneg _) B.coe_nonneg)
  calc
    _ ≤ ∫ z, (B : ℝ) * (‖k z.1‖ * ‖g z.2‖) ∂μ.prod ν :=
      integral_mono_ae (hK.bdd_mul hF hB).norm hM hdom
    _ = _ := by rw [integral_const_mul, hprod, mul_assoc]

/-- The norm of the integral of a series of weighted kernels cut to measurable slices, minus the
integral of the `i₀` term, is at most `B * V * ∑' i, a i`. Only the other slices need volume at
most `V` and integrated kernel norms bounded by the summable majorant `a`; the distinguished slice
only needs finite volume. The weight, bounded by `B`, need not factor. -/
theorem norm_integral_tsum_sub_integral_le_of_mul_indicator_snd {𝕜 X Y ι : Type*}
    [NormedRing 𝕜] [NormOneClass 𝕜] [NormedSpace ℝ 𝕜]
    [Countable ι] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (i₀ : ι) {k : ι → X → 𝕜} (hk : ∀ i, Integrable (k i) μ)
    {A : ι → Set Y} (hA : ∀ i, MeasurableSet (A i)) (hvol₀ : ν (A i₀) ≠ ∞) {V : ℝ≥0}
    (hvol : ∀ i ≠ i₀, ν (A i) ≤ (V : ℝ≥0∞)) {F : X × Y → 𝕜}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {B : ℝ≥0}
    (hB : ∀ᵐ z ∂μ.prod ν, ‖F z‖ ≤ (B : ℝ)) {a : ({i₀}ᶜ : Set ι) → ℝ} (ha : Summable a)
    (hmajor : ∀ i : ({i₀}ᶜ : Set ι), (∫ x, ‖k i x‖ ∂μ) ≤ a i) :
    ‖(∫ z, (∑' i, F z * (k i z.1 * (A i).indicator (fun _ ↦ (1 : 𝕜)) z.2)) ∂μ.prod ν) -
      ∫ z, F z * (k i₀ z.1 * (A i₀).indicator (fun _ ↦ (1 : 𝕜)) z.2) ∂μ.prod ν‖ ≤
      (B : ℝ) * V * ∑' i, a i := by
  let f i (z : X × Y) := F z * (k i z.1 * (A i).indicator (fun _ ↦ (1 : 𝕜)) z.2)
  have hfinite (i : ι) : ν (A i) ≠ ∞ := by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hvol₀
    · exact ((hvol i hi).trans_lt ENNReal.coe_lt_top).ne
  have hI i : Integrable ((A i).indicator (fun _ ↦ (1 : 𝕜))) ν :=
    (integrable_indicator_iff (hA i)).mpr (integrableOn_const (hfinite i))
  have hf i : Integrable (f i) (μ.prod ν) := ((hk i).mul_prod (hI i)).bdd_mul hF hB
  have hbound (i : ({i₀}ᶜ : Set ι)) :
      (∫ z, ‖f i z‖ ∂μ.prod ν) ≤ ((B : ℝ) * V) * a i := by
    have hterm := integral_norm_mul_mul_prod_le (hk i) (hI i) hF hB
    have hmass : (∫ y, ‖(A i).indicator (fun _ ↦ (1 : 𝕜)) y‖ ∂ν) = ν.real (A i) := by
      simp_rw [norm_indicator_eq_indicator_norm, norm_one]
      exact integral_indicator_one (hA i)
    rw [hmass] at hterm
    refine hterm.trans ?_
    have hν : ν.real (A i) ≤ (V : ℝ) := by
      simpa only [measureReal_def, ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top (hvol i (mem_compl_singleton_iff.mp i.property))
    calc
      _ = ((B : ℝ) * ν.real (A i)) * (∫ x, ‖k i x‖ ∂μ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hν B.coe_nonneg) (hmajor i)
        (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
  have hsTail : Summable fun i : ({i₀}ᶜ : Set ι) ↦ ∫ z, ‖f i z‖ ∂μ.prod ν :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound (ha.mul_left _)
  change ‖(∫ z, (∑' i, f i z) ∂μ.prod ν) - ∫ z, f i₀ z ∂μ.prod ν‖ ≤ _
  exact (norm_integral_tsum_sub_integral_le i₀ hf hsTail).trans
    (by rw [← tsum_mul_left]; exact hsTail.tsum_le_tsum hbound (ha.mul_left _))

end TauCeti
