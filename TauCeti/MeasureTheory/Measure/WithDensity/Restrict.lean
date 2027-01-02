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
A density that is measurable only on a measurable set can be replaced by a measurable one that
agrees with it on that set (`MeasureTheory.exists_measurable_le_eqOn_withDensity_eq`). In
particular a real density that is continuous near a point can be replaced by a measurable one
that agrees with it near that point
(`MeasureTheory.exists_measurable_eventuallyEq_withDensity_ofReal_eq`). In both results the
reference measure is s-finite.

## References

* [Tau Ceti PR #58400](https://github.com/TauCetiProject/TauCeti/pull/58400) by Vilin97 (closed),
  an earlier proof of `MeasureTheory.withDensity_apply_of_aemeasurable`, by a measurable superset
  adapted to the simple approximants of the density.
-/

public section

open Filter
open scoped ENNReal Topology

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

/-- **Measurable representatives of a density.** Every density `f` of an s-finite measure `μ` can
be replaced by a measurable density below it. If `f` is measurable on a measurable set `s`, the
new density can be chosen equal to `f` everywhere on `s`. -/
theorem exists_measurable_le_eqOn_withDensity_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hf : Measurable (s.domRestrict f)) :
    ∃ g, Measurable g ∧ g ≤ f ∧ Set.EqOn g f s ∧ μ.withDensity g = μ.withDensity f := by
  classical
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_withDensity_eq μ f
  refine ⟨s.piecewise f g, measurable_of_restrict_of_restrict_compl hs ?_ ?_,
    Set.piecewise_le (fun _ _ ↦ le_rfl) fun x _ ↦ hgf x, Set.piecewise_eqOn s f g, ?_⟩
  · rwa [Set.domRestrict_piecewise]
  · rw [Set.domRestrict_piecewise_compl]
    exact hg.comp measurable_subtypeVal
  · rw [← Measure.restrict_add_restrict_compl (μ := μ.withDensity _) hs,
      restrict_withDensity hs, restrict_withDensity hs.compl,
      withDensity_congr_ae (piecewise_ae_eq_restrict hs.nullMeasurableSet),
      withDensity_congr_ae (piecewise_ae_eq_restrict_compl hs.nullMeasurableSet),
      ← restrict_withDensity hs,
      ← restrict_withDensity hs.compl, heq, Measure.restrict_add_restrict_compl hs]

/-- **Measurable representatives of a real density near a point of continuity.** If a real function
`f` is continuous at every point near `x` and `μ` is s-finite, then there is a measurable function
that equals `f` near `x` and gives the same weighted measure as `f`. -/
theorem exists_measurable_eventuallyEq_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} [SFinite μ] {f : α → ℝ} {x : α}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    ∃ g : α → ℝ, Measurable g ∧ g =ᶠ[𝓝 x] f ∧
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)) =
        μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  classical
  obtain ⟨V, hfV, hV, hx⟩ := eventually_nhds_iff.mp hf
  have hfVm : Measurable (V.domRestrict f) :=
    ContinuousOn.domRestrict (fun y hy ↦ (hfV y hy).continuousWithinAt) |>.measurable
  obtain ⟨g, hg, hgf, hgV, hgμ⟩ := exists_measurable_le_eqOn_withDensity_eq (μ := μ)
    hV.measurableSet (f := fun y ↦ ENNReal.ofReal (f y)) (ENNReal.measurable_ofReal.comp hfVm)
  refine ⟨V.piecewise f fun y ↦ (g y).toReal,
    measurable_of_restrict_of_restrict_compl hV.measurableSet ?_ ?_,
    (Set.piecewise_eqOn V f _).eventuallyEq_of_mem (hV.mem_nhds hx), ?_⟩
  · rwa [Set.domRestrict_piecewise]
  · rw [Set.domRestrict_piecewise_compl]
    exact hg.ennreal_toReal.comp measurable_subtypeVal
  · rw [← hgμ]
    congr 1 with y
    by_cases hy : y ∈ V
    · rw [Set.piecewise_eq_of_mem _ _ _ hy, hgV hy]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgf y))]

end MeasureTheory
