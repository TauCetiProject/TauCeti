/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Summing period errors on product measures

In an unfolded Poincaré period, a coset contributes an archimedean kernel restricted to a
finite-place slice. Absolute integration bounds the term by the product of the slice volume,
the integrated kernel norm and a uniform bound for the form. A summable majorant for the
integrated kernel norms then bounds the error after removing the distinguished coset term.

This is the product-integration and summation step in `New.Exchange.norm_poincare_period_sub_le`
in `New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace MeasureTheory

open Set
open scoped ENNReal NNReal

/-- A bounded measurable weight times a kernel on the first factor, cut to a measurable slice of
finite measure in the second factor, is integrable. Its integral of the norm is bounded by the
weight bound times the slice volume times the integral of the norm of the kernel. -/
theorem Integrable.mul_indicator_snd_integral_norm_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {k : X → 𝕜} (hk : Integrable k μ) {A : Set Y}
    (hA : MeasurableSet A) (hvol : ν A ≠ ∞) {F : X × Y → 𝕜}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {B : ℝ≥0}
    (hB : ∀ᵐ z ∂μ.prod ν, ‖F z‖ ≤ (B : ℝ)) :
    let f := fun z : X × Y ↦ F z * (k z.1 * A.indicator (fun _ ↦ (1 : 𝕜)) z.2)
    Integrable f (μ.prod ν) ∧
      (∫ z, ‖f z‖ ∂μ.prod ν) ≤ (B : ℝ) * (∫ x, ‖k x‖ ∂μ) * ν.real A := by
  intro f
  have hI : Integrable (A.indicator (fun _ ↦ (1 : 𝕜))) ν :=
    (integrable_indicator_iff hA).mpr (integrableOn_const hvol)
  have hK := hk.mul_prod hI
  have hM := hK.norm.const_mul (B : ℝ)
  have hdom : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ (B : ℝ) * ‖k z.1 * A.indicator (fun _ ↦ (1 : 𝕜)) z.2‖ := by
    filter_upwards [hB] with z hz
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hf := hM.mono' (hF.mul hK.aestronglyMeasurable) hdom
  refine ⟨hf, (integral_mono_ae hf.norm hM hdom).trans_eq ?_⟩
  simp_rw [norm_mul, norm_indicator_eq_indicator_norm, norm_one]
  have hmass : (∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y ∂ν) = ν.real A :=
    integral_indicator_one hA
  rw [integral_const_mul, integral_prod_mul (fun x ↦ ‖k x‖) (A.indicator fun _ ↦ 1),
    hmass, mul_assoc]

/-- Bound the error after removing one term from the integral of a series of kernels with
finite-place support. The weights on the product need not factor. The archimedean `L¹` majorant
is summed only over the other terms, and each finite-place slice has volume at most `V`. -/
theorem norm_integral_tsum_sub_le_of_coset_bounds {𝕜 X Y ι : Type*} [RCLike 𝕜] [Countable ι]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (i₀ : ι) {k : ι → X → 𝕜} (hk : ∀ i, Integrable (k i) μ)
    {A : ι → Set Y} (hA : ∀ i, MeasurableSet (A i)) (hvol₀ : ν (A i₀) ≠ ∞) {V : ℝ≥0}
    (hvol : ∀ i ≠ i₀, ν (A i) ≤ (V : ℝ≥0∞)) {F : X × Y → 𝕜}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {B : ℝ≥0}
    (hB : ∀ᵐ z ∂μ.prod ν, ‖F z‖ ≤ (B : ℝ)) {a : {i // i ≠ i₀} → ℝ} (ha : Summable a)
    (hmajor : ∀ i : {i // i ≠ i₀}, (∫ x, ‖k i x‖ ∂μ) ≤ a i) :
    let f := fun i (z : X × Y) ↦ F z * (k i z.1 * (A i).indicator (fun _ ↦ (1 : 𝕜)) z.2)
    ‖(∫ z, (∑' i, f i z) ∂μ.prod ν) - ∫ z, f i₀ z ∂μ.prod ν‖ ≤
      (B : ℝ) * V * ∑' i, a i := by
  classical
  intro f
  have hfinite (i : ι) : ν (A i) ≠ ∞ := by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hvol₀
    · exact ((hvol i hi).trans_lt ENNReal.coe_lt_top).ne
  have hterm i := (hk i).mul_indicator_snd_integral_norm_le (hA i) (hfinite i) hF hB
  have hbound (i : {i // i ≠ i₀}) : (∫ z, ‖f i z‖ ∂μ.prod ν) ≤ ((B : ℝ) * V) * a i := by
    refine (hterm i).2.trans ?_
    have hν : ν.real (A i) ≤ (V : ℝ) := by
      simpa only [measureReal_def, ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top (hvol i i.property)
    calc
      _ = ((B : ℝ) * ν.real (A i)) * (∫ x, ‖k i x‖ ∂μ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hν B.coe_nonneg) (hmajor i)
        (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
  have hsTail : Summable fun i : {i // i ≠ i₀} ↦ ∫ z, ‖f i z‖ ∂μ.prod ν :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound (ha.mul_left _)
  have hs : Summable fun i ↦ ∫ z, ‖f i z‖ ∂μ.prod ν := by
    apply (Finset.summable_compl_iff (s := {i₀})).mp
    let e : {i // i ∉ ({i₀} : Finset ι)} ≃ {i // i ≠ i₀} :=
      Equiv.subtypeEquivRight fun _ ↦ not_congr Finset.mem_singleton
    exact e.summable_iff.mpr hsTail
  let t (i : ι) := ∫ z, f i z ∂μ.prod ν
  have ht : HasSum t (∫ z, (∑' i, f i z) ∂μ.prod ν) :=
    hasSum_integral_of_summable_integral_norm (fun i ↦ (hterm i).1) hs
  have heq : t i₀ + (∑' i : {i // i ≠ i₀}, t i) = ∑' i, t i := by
    have hsplit := ht.summable.sum_add_tsum_compl (s := {i₀})
    rw [Finset.sum_singleton, Finset.coe_singleton, Set.compl_singleton_eq] at hsplit
    exact hsplit
  have hdiff : (∫ z, (∑' i, f i z) ∂μ.prod ν) - t i₀ = ∑' i : {i // i ≠ i₀}, t i := by
    rw [← ht.tsum_eq, ← heq, add_sub_cancel_left]
  rw [hdiff]
  have hn := hsTail.of_norm_bounded
    (fun (i : {i // i ≠ i₀}) ↦ norm_integral_le_integral_norm (f i))
  calc
    _ ≤ ∑' i : {i // i ≠ i₀}, ‖t i‖ := norm_tsum_le_tsum_norm hn.norm
    _ ≤ ∑' i : {i // i ≠ i₀}, ((B : ℝ) * V) * a i :=
      hn.norm.tsum_le_tsum (fun i ↦ (norm_integral_le_integral_norm (f i)).trans (hbound i))
        (ha.mul_left _)
    _ = _ := tsum_mul_left

end MeasureTheory
