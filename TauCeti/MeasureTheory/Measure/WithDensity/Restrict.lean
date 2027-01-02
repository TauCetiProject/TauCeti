/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted measures and restrictions

The formula `(μ.withDensity f) s = ∫⁻ x in s, f x ∂μ` for a weighted measure on an arbitrary set
`s` holds when `s` has finite reference measure, even if the reference measure is not s-finite
(`MeasureTheory.withDensity_apply_of_ne_top`). It holds for every set and every reference measure
when the density is almost everywhere measurable
(`MeasureTheory.withDensity_apply_of_aemeasurable`).
An almost everywhere measurable density gives the same null sets as restricting the
reference measure to the set where the density is nonzero.
A density with a positive lower bound almost everywhere on a set gives a measure which dominates
the reference measure there, up to a finite factor
(`MeasureTheory.Measure.exists_restrict_le_smul_withDensity`).
If `φ` is almost everywhere measurable for `μ.restrict D`, the image under `φ` of the measure with
density `g` with respect to `μ.restrict D` gives a measurable set `A` the integral of `g` over
`φ ⁻¹' A ∩ D`, for any `g` and `D`
(`MeasureTheory.Measure.map_withDensity_restrict_apply`).

## References

* [Tau Ceti PR #58400](https://github.com/TauCetiProject/TauCeti/pull/58400) by Vilin97 (closed),
  an earlier proof of `MeasureTheory.withDensity_apply_of_aemeasurable`, by a measurable superset
  adapted to the simple approximants of the density.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- Weighting by an almost everywhere measurable density gives the same almost-everywhere
filter as restricting to the set where the density is nonzero. -/
theorem ae_withDensity_eq_ae_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ae (μ.withDensity f) = ae (μ.restrict {x | f x ≠ 0}) := by
  ext s
  exact ae_withDensity_iff_ae_restrict' hf

/-- On a set of finite reference measure, the weighted measure equals the lower integral
of the density, without a measurability assumption on the set. -/
theorem withDensity_apply_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ≥0∞) {s : Set α} (hs : μ s ≠ ∞) :
    μ.withDensity f s = ∫⁻ a in s, f a ∂μ := by
  refine le_antisymm ((measure_mono (subset_toMeasurable μ s)).trans ?_) (withDensity_apply_le f s)
  rw [withDensity_apply _ (measurableSet_toMeasurable μ s), Measure.restrict_toMeasurable hs]

/-- The weighted measure of an arbitrary set, for a density taking finitely many values. -/
private theorem withDensity_simpleFunc_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : SimpleFunc α ℝ≥0∞) (s : Set α) : μ.withDensity φ s = ∫⁻ x in s, φ x ∂μ := by
  have h : μ.withDensity φ = ∑ r ∈ φ.range, r • μ.restrict (φ ⁻¹' {r}) := by
    ext t ht
    rw [withDensity_apply _ ht, SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral]
    simp [Measure.restrict_apply, ht, φ.measurableSet_fiber, Set.inter_comm]
  rw [h, SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral]
  simp [Measure.restrict_apply, Measure.restrict_apply', φ.measurableSet_fiber, Set.inter_comm]

/-- For an almost everywhere measurable density, the weighted measure of any set, measurable or not,
equals the lower integral of the density over it. The reference measure is arbitrary. -/
theorem withDensity_apply_of_aemeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (s : Set α) :
    μ.withDensity f s = ∫⁻ x in s, f x ∂μ := by
  rw [withDensity_congr_ae hf.ae_eq_mk, lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)]
  -- Write the density as a countable sum of simple functions.
  set φ : ℕ → SimpleFunc α ℝ≥0∞ := fun n ↦ (SimpleFunc.eapproxDiff (hf.mk f) n).map (↑)
  have hφ : hf.mk f = ∑' n, ⇑(φ n) := by
    ext x
    rw [ENNReal.tsum_apply]
    exact (SimpleFunc.tsum_eapproxDiff _ hf.measurable_mk x).symm
  rw [hφ, withDensity_tsum fun n ↦ (φ n).measurable, Measure.sum_apply_of_countable]
  simp_rw [withDensity_simpleFunc_apply, ENNReal.tsum_apply]
  exact (lintegral_tsum fun n ↦ (φ n).measurable.aemeasurable).symm

/-- Weighting commutes with restriction to any set of finite reference measure. -/
theorem restrict_withDensity_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ≥0∞) {s : Set α} (hs : μ s ≠ ∞) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  ext t ht
  rw [Measure.restrict_apply ht, withDensity_apply _ ht, Measure.restrict_restrict ht,
    withDensity_apply_of_ne_top _ (ne_top_of_le_ne_top hs (measure_mono Set.inter_subset_right))]

/-- If `φ` is almost everywhere measurable for `μ.restrict D`, then the image under `φ` of the
measure with density `g` with respect to `μ.restrict D` gives a measurable set `A` the integral of
`g` over the part of `D` that `φ` maps to `A`. No measurability of `g` or `D` is assumed. -/
theorem Measure.map_withDensity_restrict_apply {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (g : X → ℝ≥0∞) (D : Set X) {φ : X → Y}
    (hφ : AEMeasurable φ (μ.restrict D)) {A : Set Y} (hA : MeasurableSet A) :
    ((μ.restrict D).withDensity g).map φ A = ∫⁻ x in φ ⁻¹' A ∩ D, g x ∂μ := by
  have h := hφ.nullMeasurableSet_preimage hA
  rw [Measure.map_apply_of_aemeasurable (hφ.mono_ac (withDensity_absolutelyContinuous _ g)) hA,
    withDensity_apply₀ g h, Measure.restrict_restrict₀ h]

/-- **A weight bounded below dominates the reference measure.** If `w` is at least `c ≠ 0` almost
everywhere for `ν` restricted to `K`, then this restriction is at most a finite multiple of `ν` with
density `w`. Neither `K` nor `w` needs to be measurable. -/
theorem Measure.exists_restrict_le_smul_withDensity {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {w : X → ℝ≥0∞} {K : Set X} {c : ℝ≥0∞} (hc : c ≠ 0) (hw : ∀ᵐ x ∂ν.restrict K, c ≤ w x) :
    ∃ C ≠ ∞, ν.restrict K ≤ C • ν.withDensity w := by
  -- The lower bound may be infinite, so replace it by a finite one.
  have h0 : min c 1 ≠ 0 := by simp [hc]
  have ht : min c 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h : min c 1 • ν.restrict K ≤ ν.withDensity w := by
    rw [← withDensity_const]
    exact (withDensity_mono (hw.mono fun x hx ↦ (min_le_left _ _).trans hx)).trans
      (withDensity_mono_measure Measure.restrict_le_self)
  refine ⟨(min c 1)⁻¹, ENNReal.inv_ne_top.2 h0, ?_⟩
  calc ν.restrict K = (min c 1)⁻¹ • min c 1 • ν.restrict K := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0 ht, one_smul]
    _ ≤ (min c 1)⁻¹ • ν.withDensity w := by gcongr

end MeasureTheory
