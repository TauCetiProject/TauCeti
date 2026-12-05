/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.ExtChartAt.PartialHomeomorph

/-!
# Chart almost-everywhere measurability and density measures

For a positive continuous density measure `μ` on a manifold `M`
(`TauCeti.IsPositiveDensityMeasure`), a map `u : M → N` into a measurable space is chart
almost-everywhere measurable (`TauCeti.IsChartAEMeasurableMap`) exactly when it is almost
everywhere measurable for `μ`, provided `M` is second countable
(`TauCeti.IsPositiveDensityMeasure.isChartAEMeasurableMap_iff`). In
particular almost everywhere measurability is the same for all such measures, for instance for the
Riemannian volume measures of all continuous metrics. For maps into a second-countable
pseudo-metrizable space with its Borel sets, this is almost everywhere strong measurability
(`TauCeti.IsPositiveDensityMeasure.isChartAEMeasurableMap_iff_aestronglyMeasurable`).

* A partial homeomorphism `e` with measurable source and target carries almost everywhere
  measurability on its source for `μ` to almost everywhere measurability of `f ∘ e.symm` for the
  image measure `(μ.restrict e.source).map e`
  (`PartialHomeomorph.aemeasurable_restrict_source_iff`).
* In a preferred chart, the image of `μ` is `volume` on the chart target weighted by a positive
  density, which has the same null sets
  (`TauCeti.IsPositiveDensityMeasure.aemeasurable_restrict_extChartAt_source_iff`).
* Countably many chart sources cover a second-countable `M`, and almost everywhere measurability
  for `μ` is almost everywhere measurability on each of them.

This is the density-measure characterization of chart measurability in
SobolevMapsBetweenManifolds §3.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Manifold

section PartialHomeomorph

variable {X Y β : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace β]
  {μ : Measure X} {f : X → β}

/-- **Transport by a partial homeomorphism.** A partial homeomorphism `e` with measurable source and
target carries almost everywhere measurability on its source for `μ` to almost everywhere
measurability of `f ∘ e.symm` for the image measure `(μ.restrict e.source).map e`. -/
theorem PartialHomeomorph.aemeasurable_restrict_source_iff (e : PartialHomeomorph X Y)
    (hs : MeasurableSet e.source) (ht : MeasurableSet e.target) :
    AEMeasurable f (μ.restrict e.source) ↔
      AEMeasurable (f ∘ e.symm) ((μ.restrict e.source).map e) := by
  have he : AEMeasurable e (μ.restrict e.source) := e.continuousOn.aemeasurable hs
  -- The image measure lives on the target, where `e.symm` is continuous.
  have hconc : ∀ᵐ y ∂(μ.restrict e.source).map e, y ∈ e.target :=
    (ae_map_iff he ht).2 <| ae_restrict_of_forall_mem hs fun x hx ↦ e.map_source hx
  have hsymm : AEMeasurable e.symm ((μ.restrict e.source).map e) := by
    have := e.continuousOn_symm.aemeasurable ht (μ := (μ.restrict e.source).map e)
    rwa [Measure.restrict_eq_self_of_ae_mem hconc] at this
  have hleft : e.symm ∘ e =ᵐ[μ.restrict e.source] id :=
    ae_restrict_of_forall_mem hs fun x hx ↦ e.left_inv hx
  have hback : ((μ.restrict e.source).map e).map e.symm = μ.restrict e.source := by
    rw [AEMeasurable.map_map_of_aemeasurable hsymm he, Measure.map_congr hleft, Measure.map_id]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_aemeasurable he).congr ?_⟩
  · rw [← hback] at h
    exact h.comp_aemeasurable hsymm
  · filter_upwards [hleft] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, id]

end PartialHomeomorph

namespace TauCeti

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace N] {u : M → N} [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **Almost everywhere measurability in a chart.** For a positive continuous density measure `μ`,
a map is almost everywhere measurable for `μ` on the source of the preferred chart at `x` exactly
when its chart representative is almost everywhere measurable on the chart target for `volume`. -/
theorem IsPositiveDensityMeasure.aemeasurable_restrict_extChartAt_source_iff
    (hμ : IsPositiveDensityMeasure I μ) (x : M) :
    AEMeasurable u (μ.restrict (extChartAt I x).source) ↔
      AEMeasurable (u ∘ (extChartAt I x).symm) (volume.restrict (extChartAt I x).target) := by
  have htransport := (extChartAtPartialHomeomorph I x).aemeasurable_restrict_source_iff
    (μ := μ) (f := u)
    (by rw [extChartAtPartialHomeomorph_source]; exact (isOpen_extChartAt_source x).measurableSet)
    (by rw [extChartAtPartialHomeomorph_target]; exact measurableSet_extChartAt_target x)
  rw [extChartAtPartialHomeomorph_source, extChartAtPartialHomeomorph_coe,
    extChartAtPartialHomeomorph_coe_symm] at htransport
  obtain ⟨w, hwc, hwpos, hw⟩ := hμ.exists_density x volume
  rw [htransport, hw]
  -- A positive density has the same null sets as `volume` on the chart target.
  have hac : volume.restrict (extChartAt I x).target ≪
      (volume.restrict (extChartAt I x).target).withDensity fun y ↦ ENNReal.ofReal (w y) :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hwc.aemeasurable (measurableSet_extChartAt_target x)))
      (ae_restrict_of_forall_mem (measurableSet_extChartAt_target x) fun y hy ↦
        (ENNReal.ofReal_pos.2 (hwpos y hy)).ne')
  exact ⟨fun h ↦ h.mono_ac hac, fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩

/-- **Chart measurability for a density measure.** On a second-countable manifold, a map is chart
almost-everywhere measurable exactly when it is almost everywhere measurable for a positive
continuous density measure `μ`. In particular almost everywhere measurability is the same for all
such measures. -/
theorem IsPositiveDensityMeasure.isChartAEMeasurableMap_iff [SecondCountableTopology M]
    (hμ : IsPositiveDensityMeasure I μ) : IsChartAEMeasurableMap I u ↔ AEMeasurable u μ := by
  refine TauCeti.isChartAEMeasurableMap_iff.trans ⟨fun hu ↦ ?_, fun hu x ↦
    (hμ.aemeasurable_restrict_extChartAt_source_iff x).1 hu.restrict⟩
  -- Countably many chart sources cover `M`.
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds fun x : M ↦
    (isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x)
  have : Countable s := hs.to_subtype
  rw [← Measure.restrict_univ (μ := μ), ← hcover, biUnion_eq_iUnion, aemeasurable_iUnion_iff]
  exact fun x ↦ (hμ.aemeasurable_restrict_extChartAt_source_iff x).2 (hu x)

/-- For maps into a second-countable pseudo-metrizable space with its Borel sets, chart
almost-everywhere measurability is almost everywhere strong measurability for a positive continuous
density measure on a second-countable manifold. -/
theorem IsPositiveDensityMeasure.isChartAEMeasurableMap_iff_aestronglyMeasurable
    [SecondCountableTopology M] {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F] {v : M → F}
    (hμ : IsPositiveDensityMeasure I μ) :
    IsChartAEMeasurableMap I v ↔ AEStronglyMeasurable v μ :=
  hμ.isChartAEMeasurableMap_iff.trans aestronglyMeasurable_iff_aemeasurable.symm

end TauCeti
