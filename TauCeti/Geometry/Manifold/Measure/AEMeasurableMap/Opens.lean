/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Chart almost-everywhere measurable maps on open subsets

Chart almost-everywhere measurability (`TauCeti.IsChartAEMeasurableMap`) of a map on a manifold
passes to open subsets, with the charts they inherit
(`TauCeti.IsChartAEMeasurableMap.comp_subtypeVal`), and on a boundaryless `C¹` manifold it is a
local condition on the source: it can be tested on the sets of any open cover
(`TauCeti.isChartAEMeasurableMap_iff_of_iSup_eq_top`). The cover need not be countable, since each
chart target is second countable.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace N] {u : M → N}

/-- The restriction of a chart almost-everywhere measurable map to an open subset is one. -/
theorem IsChartAEMeasurableMap.comp_subtypeVal [OpensMeasurableSpace E]
    (hu : IsChartAEMeasurableMap I u) (U : Opens M) :
    IsChartAEMeasurableMap I (u ∘ ((↑) : U → M)) := isChartAEMeasurableMap_iff.2 fun x ↦ by
  refine ((isChartAEMeasurableMap_iff.1 hu x).mono_set (U.extChartAt_target_subset x)).congr ?_
  refine ae_restrict_of_forall_mem (measurableSet_extChartAt_target x) fun y hy ↦ ?_
  simp only [Function.comp_apply, U.coe_extChartAt_symm_apply x hy]

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M]

/-- **Locality.** On a boundaryless `C¹` manifold, a map is chart almost-everywhere measurable when
every point has an open neighbourhood on which its restriction is. -/
theorem isChartAEMeasurableMap_of_forall_exists_opens
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ IsChartAEMeasurableMap I (u ∘ ((↑) : U → M))) :
    IsChartAEMeasurableMap I u := isChartAEMeasurableMap_iff.2 fun x ↦ by
  refine aemeasurable_extend_of_forall_exists (IsManifold.chart_mem_maximalAtlas x) fun z _ ↦ ?_
  obtain ⟨U, hzU, hU⟩ := h z
  refine ⟨(chartAt H z).restr U,
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas z) U.isOpen,
    by simp [U.isOpen.interior_eq, hzU], ?_⟩
  rw [U.extend_restr_chartAt_target hzU]
  refine (isChartAEMeasurableMap_iff.1 hU ⟨z, hzU⟩).congr
    (ae_restrict_of_forall_mem (measurableSet_extChartAt_target _) fun w hw ↦ ?_)
  simp only [Function.comp_apply, U.extend_restr_chartAt_symm_apply hzU hw]

/-- **Sheaf property.** On a boundaryless `C¹` manifold covered by open sets `U i`, a map is chart
almost-everywhere measurable exactly when each restriction is. -/
theorem isChartAEMeasurableMap_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    IsChartAEMeasurableMap I u ↔ ∀ i, IsChartAEMeasurableMap I (u ∘ ((↑) : U i → M)) := by
  refine ⟨fun hu i ↦ hu.comp_subtypeVal (U i), fun h ↦
    isChartAEMeasurableMap_of_forall_exists_opens fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.symm ▸ Opens.mem_top x : x ∈ iSup U)
  exact ⟨U i, hi, h i⟩

end TauCeti
