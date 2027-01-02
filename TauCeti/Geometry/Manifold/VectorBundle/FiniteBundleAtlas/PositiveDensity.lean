/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import TauCeti.Geometry.Manifold.Measure.Chart.Subchart
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Positive density measures read in a finite bundle atlas

Let `M` be a manifold without boundary modelled on a finite-dimensional real normed space `E`
with an additive Haar measure `μ`, let `ν` be a positive continuous density measure on `M`
(`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume, and let `A` be a finite bundle
atlas of a fibre bundle over `M`. The chart domains of `A` cover `M`, and in each chart `ν` reads
as `μ` weighted by a positive continuous density. So questions about `ν` reduce to the chart
images of `A` with the measure `μ`:

* a property holding `μ`-almost everywhere on every chart image, at the point of `M` read there,
  holds `ν`-almost everywhere (`TauCeti.FiniteBundleAtlas.ae_of_forall_ae_restrict_image`);
* a function whose readings in all charts are almost everywhere strongly measurable on the chart
  images is almost everywhere strongly measurable for `ν`
  (`TauCeti.FiniteBundleAtlas.aestronglyMeasurable_of_forall`);
* on the domain of a chart, the reading of `ν` in the chart and `μ` on the chart image are bounded
  by constant multiples of each other
  (`TauCeti.FiniteBundleAtlas.exists_map_restrict_dom_le_smul_and_restrict_image_le_smul`),
  because the density of `ν` lies between two positive constants on the compact chart image of the
  closure of the domain;
* lower integrals against `ν` are at most a constant times the sum of the lower integrals of the
  chart readings over the chart images (`TauCeti.FiniteBundleAtlas.exists_lintegral_le`).

## Main results

* `TauCeti.FiniteBundleAtlas.ae_of_forall_ae_restrict_image`: chartwise almost everywhere
  implies `ν`-almost everywhere.
* `TauCeti.FiniteBundleAtlas.aestronglyMeasurable_of_forall`: chartwise measurability implies
  measurability for `ν`.
* `TauCeti.FiniteBundleAtlas.exists_map_restrict_dom_le_smul_and_restrict_image_le_smul`:
  `ν` and `μ` bound each other in each chart.
* `TauCeti.FiniteBundleAtlas.exists_lintegral_le`: lower integrals against `ν` are controlled by
  the chart integrals.
-/

public section

open Bundle MeasureTheory Set
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace FiniteBundleAtlas

section Topological

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] {A : FiniteBundleAtlas E M F V}

/-- The reading in chart `i` of a measure on the chart domain is the restriction to the chart image
of its reading on the whole chart source. -/
theorem map_restrict_dom_eq_restrict_map_restrict_source (ν : Measure M) (i : Fin A.n) :
    (ν.restrict (A.dom i)).map (A.chart i) =
      ((ν.restrict (A.chart i).source).map (A.chart i)).restrict (A.image i) := by
  -- Chart `i` restricted to its domain is a smaller chart, whose target is the chart image.
  let e := (A.chart i).restrOpen (A.dom i) (A.isOpen_dom i)
  have hsource : e.source = A.dom i := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 (A.dom_subset_chart_source i)]
  have htarget : e.target = A.image i := by
    rw [← e.image_source_eq_target, hsource, OpenPartialHomeomorph.coe_restrOpen]
    exact Set.ext fun _ ↦ A.mem_image.symm
  have h := OpenPartialHomeomorph.map_restrict_source_eq_restrict_map_restrict_source (e := e)
    (e₁ := A.chart i) (htarget ▸ fun _ hy ↦ (A.image_subset_target_inter_preimage_baseSet i hy).1)
    (by rw [OpenPartialHomeomorph.coe_restrOpen_symm]; exact eqOn_refl _ _) ν
  rwa [hsource, htarget, OpenPartialHomeomorph.coe_restrOpen] at h

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas E M F V) {μ : Measure E} [μ.IsAddHaarMeasure] {ν : Measure M}

variable {A}

/-- A subset of the domain of chart `i` is `ν`-null when its image in chart `i` is `μ`-null. -/
private theorem measure_eq_zero_of_image (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) {i : Fin A.n}
    {s : Set M} (hs : s ⊆ A.dom i) (h : μ (A.chart i '' s) = 0) : ν s = 0 := by
  have hsub : s ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    rw [extChartAt_modelWithCornersSelf_eq]
    exact hs.trans (A.dom_subset_chart_source i)
  rw [hν.measure_eq_zero_iff_image_of_subset hsub μ, extChartAt_modelWithCornersSelf_eq]
  exact h

/-- **Chartwise almost everywhere implies almost everywhere.** If, for every chart `i` of `A`,
a property `P` holds at the point read at `y` for `μ`-almost every `y` of the chart image, then
`P` holds `ν`-almost everywhere. -/
theorem ae_of_forall_ae_restrict_image (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) {P : M → Prop}
    (h : ∀ i, ∀ᵐ y ∂μ.restrict (A.image i), P ((A.chart i).symm y)) : ∀ᵐ x ∂ν, P x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ mem_iUnion.2 ?_)
    (measure_iUnion_null fun i ↦ measure_eq_zero_of_image (μ := μ) hν
      (inter_subset_right (s := {x | ¬P x}) (t := A.dom i)) ?_)
  · obtain ⟨i, hi⟩ := A.exists_mem_dom x
    exact ⟨i, hx, hi⟩
  · have hi := h i
    rw [ae_restrict_iff' (A.image i).isOpen.measurableSet, ae_iff] at hi
    refine measure_mono_null ?_ hi
    rintro _ ⟨x, ⟨hx, hdom⟩, rfl⟩
    simp only [mem_ofPred_eq, Classical.not_imp]
    refine ⟨A.mem_image.2 ⟨x, hdom, rfl⟩, ?_⟩
    rwa [(A.chart i).left_inv (A.dom_subset_chart_source i hdom)]

/-- **Chartwise measurability implies measurability.** A function on `M` whose reading in every
chart of `A` is almost everywhere strongly measurable on the chart image is almost everywhere
strongly measurable for `ν`. -/
theorem aestronglyMeasurable_of_forall (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) {G : Type*}
    [TopologicalSpace G] [TopologicalSpace.PseudoMetrizableSpace G] {g : M → G}
    (h : ∀ i, AEStronglyMeasurable (fun y ↦ g ((A.chart i).symm y)) (μ.restrict (A.image i))) :
    AEStronglyMeasurable g ν := by
  rw [← Measure.restrict_univ (μ := ν), ← A.iUnion_dom, aestronglyMeasurable_iUnion_iff]
  intro i
  have hdom : MeasurableSet (A.dom i) := (A.isOpen_dom i).measurableSet
  have he : AEMeasurable (A.chart i) (ν.restrict (A.dom i)) :=
    ((A.chart i).continuousOn.mono (A.dom_subset_chart_source i)).aemeasurable hdom
  -- The chart image of `ν` on the chart domain has no more null sets than `μ` on the chart image.
  have hac : (ν.restrict (A.dom i)).map (A.chart i) ≪ μ.restrict (A.image i) := by
    refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
    rw [Measure.map_apply_of_aemeasurable he hB, Measure.restrict_apply' hdom]
    refine measure_eq_zero_of_image hν inter_subset_right (measure_mono_null ?_
      ((Measure.restrict_apply hB).symm.trans hB0))
    rintro _ ⟨x, ⟨hxB, hx⟩, rfl⟩
    exact ⟨hxB, A.mem_image.2 ⟨x, hx, rfl⟩⟩
  refine (((h i).mono_ac hac).comp_aemeasurable he).congr ?_
  filter_upwards [ae_restrict_mem hdom] with x hx
  simp only [Function.comp_apply, (A.chart i).left_inv (A.dom_subset_chart_source i hx)]

/-- **A positive density measure and Haar measure bound each other in a chart.** On the domain of
chart `i`, the reading of `ν` in the chart and the restriction of `μ` to the chart image are bounded
by a constant multiple of each other. -/
theorem exists_map_restrict_dom_le_smul_and_restrict_image_le_smul
    (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) (μ : Measure E) [μ.IsAddHaarMeasure] (i : Fin A.n) :
    ∃ C : ℝ≥0, (ν.restrict (A.dom i)).map (A.chart i) ≤ C • μ.restrict (A.image i) ∧
      μ.restrict (A.image i) ≤ C • (ν.restrict (A.dom i)).map (A.chart i) := by
  obtain ⟨w, hwc, hw0, hw⟩ := hν.exists_density (A.center i) μ
  rw [extChartAt_modelWithCornersSelf_eq] at hwc hw0 hw
  rw [OpenPartialHomeomorph.coe_toPartialEquiv] at hw
  set K := A.chart i '' closure (A.dom i)
  have hKt : K ⊆ (A.chart i).target :=
    (image_mono (A.closure_dom_subset_source i)).trans (A.chart i).image_source_eq_target.subset
  have hKi : (A.image i : Set E) ⊆ K := A.image_subset_chart_image_closure_dom i
  have hmeas : MeasurableSet (A.image i : Set E) := (A.image i).isOpen.measurableSet
  -- The density of `ν` is continuous and positive on the compact set `K`.
  obtain ⟨C, hle, hge⟩ := μ.exists_withDensity_ofReal_le_smul_restrict_and_restrict_le_smul
    (K := K) (A.isCompact_chart_image_closure_dom i) (hwc.mono hKt) fun y hy ↦ hw0 y (hKt hy)
  have hmap : (ν.restrict (A.dom i)).map (A.chart i) =
      ((μ.restrict K).withDensity fun y ↦ ENNReal.ofReal (w y)).restrict (A.image i) := by
    rw [map_restrict_dom_eq_restrict_map_restrict_source, hw, restrict_withDensity hmeas,
      restrict_withDensity hmeas, Measure.restrict_restrict_of_subset hKi,
      Measure.restrict_restrict_of_subset (hKi.trans hKt)]
  refine ⟨C, ?_, ?_⟩
  · simpa only [hmap, Measure.restrict_smul, Measure.restrict_restrict_of_subset hKi] using
      Measure.restrict_mono_measure hle (A.image i)
  · simpa only [hmap, Measure.restrict_smul, Measure.restrict_restrict_of_subset hKi] using
      Measure.restrict_mono_measure hge (A.image i)

/-- On the domain of chart `i`, lower integrals for `ν` are bounded by a constant times those of the
chart readings over the chart image. -/
private theorem exists_setLIntegral_dom_le (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) (i : Fin A.n) :
    ∃ K : ℝ≥0, ∀ φ : M → ℝ≥0∞, ∫⁻ x in A.dom i, φ x ∂ν ≤
      K * ∫⁻ y in A.image i, φ ((A.chart i).symm y) ∂μ := by
  obtain ⟨K, hK, -⟩ := exists_map_restrict_dom_le_smul_and_restrict_image_le_smul hν μ i
  have himage : (A.image i : Set E) = A.chart i '' A.dom i := Set.ext fun _ ↦ A.mem_image
  have hsub : A.dom i ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    rw [extChartAt_modelWithCornersSelf_eq]
    exact A.dom_subset_chart_source i
  refine ⟨K, fun φ ↦ ?_⟩
  rw [setLIntegral_eq_setLIntegral_map_extChartAt hsub, extChartAt_modelWithCornersSelf_eq,
    OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    ← himage]
  refine (lintegral_mono' ((map_restrict_dom_eq_restrict_map_restrict_source ν i).ge.trans hK)
    le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- **Lower integrals in the charts.** There is a finite constant `C` such that every lower
integral against `ν` is at most `C` times the sum over the charts of `A` of the lower integrals of
the chart readings over the chart images. -/
theorem exists_lintegral_le (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : M → ℝ≥0∞,
      ∫⁻ x, φ x ∂ν ≤ C * ∑ i, ∫⁻ y in A.image i, φ ((A.chart i).symm y) ∂μ := by
  choose K hK using fun i ↦ exists_setLIntegral_dom_le (A := A) (μ := μ) hν i
  refine ⟨∑ i, (K i : ℝ≥0∞), ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.coe_ne_top, fun φ ↦ ?_⟩
  calc ∫⁻ x, φ x ∂ν = ∫⁻ x in ⋃ i, A.dom i, φ x ∂ν := by rw [A.iUnion_dom, Measure.restrict_univ]
    _ ≤ ∑ i, ∫⁻ x in A.dom i, φ x ∂ν := (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
    _ ≤ ∑ i, K i * ∫⁻ y in A.image i, φ ((A.chart i).symm y) ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hK i φ
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        gcongr
        exact Finset.single_le_sum (f := fun i ↦ (K i : ℝ≥0∞)) (fun _ _ ↦ bot_le)
          (Finset.mem_univ i)

end FiniteBundleAtlas

end TauCeti
