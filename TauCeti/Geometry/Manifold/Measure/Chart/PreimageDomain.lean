/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Measurability in a source chart, tested over the charts of the target

Let `f : M → N` be a continuous map of manifolds. The target of the chart of `M` at `x₀` is covered
by the relatively open sets `TauCeti.chartPreimageDomain I J x₀ y₀ f` of points that `f` maps into
the chart source at `y₀`, and countably many of them suffice. Hence a map on the chart target that
is almost everywhere strongly measurable on each of these sets is so on the whole chart target. This
is how objects along `f` are treated whose coefficients use a chart of `M` and a chart of `N`. The
sets themselves are measurable (`TauCeti.measurableSet_chartPreimageDomain`). The model of `M` may
have a boundary.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}

/-- For a continuous map `f`, the part of the chart target at `x₀` that `f` maps into the chart
source at `y₀` is measurable. For a boundaryless model it is open
(`TauCeti.isOpen_chartPreimageDomain`). -/
theorem measurableSet_chartPreimageDomain [MeasurableSpace E] [OpensMeasurableSpace E]
    (hf : Continuous f) (x₀ : M) (y₀ : N) : MeasurableSet (chartPreimageDomain I J x₀ y₀ f) := by
  have hset : chartPreimageDomain I J x₀ y₀ f =
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source) := by
    ext y
    rw [mem_chartPreimageDomain, mem_inter_iff, mem_preimage, mem_preimage]
  rw [hset]
  exact (isChartMeasurable_def _).1
    (hf.isOpen_preimage _ (isOpen_extChartAt_source y₀)).isChartMeasurable x₀

/-- A map which is almost everywhere strongly measurable on the part of the chart target at `x₀`
that the continuous map `f` sends into the chart source at `y₀`, for every `y₀`, is almost
everywhere strongly measurable on the chart target. -/
theorem aestronglyMeasurable_extChartAt_target_of_forall_chartPreimageDomain
    [MeasurableSpace E] [SecondCountableTopology E] [TopologicalSpace β]
    [PseudoMetrizableSpace β] {μ : Measure E} (hf : Continuous f) {x₀ : M} {g : E → β}
    (h : ∀ y₀ : N, AEStronglyMeasurable g (μ.restrict (chartPreimageDomain I J x₀ y₀ f))) :
    AEStronglyMeasurable g (μ.restrict (extChartAt I x₀).target) := by
  obtain ⟨t, -, ht, hcover⟩ := countable_cover_nhdsWithin
    (f := fun y ↦ chartPreimageDomain I J x₀ (f ((extChartAt I x₀).symm y)) f)
    (s := (extChartAt I x₀).target) fun y hy ↦ by
      filter_upwards [self_mem_nhdsWithin,
        (continuousOn_extChartAt_symm x₀ y hy).preimage_mem_nhdsWithin <|
          (hf.isOpen_preimage _ (isOpen_extChartAt_source (I := J) _)).mem_nhds
            (mem_extChartAt_source _)] with z hz hfz
      exact mem_chartPreimageDomain.2 ⟨hz, hfz⟩
  have := ht.to_subtype
  rw [biUnion_eq_iUnion] at hcover
  exact (AEStronglyMeasurable.iUnion fun y : t ↦ h _).mono_set hcover

end TauCeti
