/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Restriction and locality of local `Lᵖ` functions on a manifold

A locally `Lᵖ` function `u` on `M` (`TauCeti.MemLpLocM`) restricts to a locally `Lᵖ` function on
every open subset `U`, for the charts that `U` inherits from `M`
(`TauCeti.MemLpLocM.comp_subtypeVal`): the inherited chart targets are subsets of the ambient
ones, on which the representatives agree. Conversely, on a boundaryless `C¹` manifold, the class is
local: a function is locally `Lᵖ` when it is so on the open sets of some cover
(`TauCeti.memLpLocM_of_forall_exists_opens`, `TauCeti.memLpLocM_iff_of_iSup_eq_top`). The proof
reads the restriction near a point `z ∈ U` in the restricted chart `(chartAt H z).restr U`, which
lies in the maximal atlas of `M` and has the target of the chart at `z` that `U` inherits
(`TopologicalSpace.Opens.extend_restr_chartAt_target`), and then uses the independence of the
atlas (`TauCeti.memLpLoc_extend_of_forall_exists`).

These are the restriction and locality properties of `SobolevMapsBetweenManifolds` §3.2.

## Main results

* `TopologicalSpace.Opens.extend_restr_chartAt_target`: the restricted chart has the target of
  the inherited chart.
* `TauCeti.MemLpLocM.comp_subtypeVal`: restriction to an open subset.
* `TauCeti.memLpLocM_iff_forall_exists_opens`, `TauCeti.memLpLocM_iff_of_iSup_eq_top`: locality
  on boundaryless `C¹` manifolds.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TopologicalSpace.Opens

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The chart `chartAt H z` restricted to an open set `U ∋ z` has the same extended target as the
chart at `z` that `U` inherits from `M`. -/
theorem extend_restr_chartAt_target (U : Opens M) {z : M} (hzU : z ∈ U) :
    (((chartAt H z).restr U).extend I).target = (extChartAt I (⟨z, hzU⟩ : U)).target := by
  rw [U.extChartAt_target_eq]
  ext w
  simp [U.isOpen.interior_eq, and_assoc, and_comm, and_left_comm]

/-- On the target of the chart at `z` that an open set `U ∋ z` inherits, the inverse of the
restricted chart `(chartAt H z).restr U`, extended, is the inverse of the inherited chart followed
by the inclusion. -/
theorem extend_restr_chartAt_symm_apply (U : Opens M) {z : M} (hzU : z ∈ U) {w : E}
    (hw : w ∈ (extChartAt I (⟨z, hzU⟩ : U)).target) :
    (((chartAt H z).restr U).extend I).symm w = ((extChartAt I (⟨z, hzU⟩ : U)).symm w : M) := by
  rw [U.coe_extChartAt_symm_apply _ hw]
  rfl

end TopologicalSpace.Opens

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {u : M → F}

/-- The restriction of a locally `Lᵖ` function on `M` to an open subset `U` is locally `Lᵖ` on
`U`, for the charts that `U` inherits from `M`. -/
theorem MemLpLocM.comp_subtypeVal [OpensMeasurableSpace E] (hu : MemLpLocM I p u) (U : Opens M) :
    MemLpLocM I p (u ∘ ((↑) : U → M)) := by
  refine memLpLocM_iff.2 fun x ↦ ?_
  refine (memLpLocM_iff.1 hu x).congr_mono (fun y hy ↦ ?_) (U.extChartAt_target_subset x)
  simp only [Function.comp_apply, U.coe_extChartAt_symm_apply x hy]

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M]

/-- **Locality.** On a boundaryless `C¹` manifold, a function is locally `Lᵖ` when every point has
an open neighbourhood `U` on which its restriction is locally `Lᵖ`. -/
theorem memLpLocM_of_forall_exists_opens
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ MemLpLocM I p (u ∘ ((↑) : U → M))) :
    MemLpLocM I p u := by
  refine memLpLocM_iff.2 fun x ↦
    memLpLoc_extend_of_forall_exists (IsManifold.chart_mem_maximalAtlas x) fun z _ ↦ ?_
  obtain ⟨U, hzU, hU⟩ := h z
  refine ⟨(chartAt H z).restr U,
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas z) U.isOpen,
    by simp [U.isOpen.interior_eq, hzU], ?_⟩
  rw [U.extend_restr_chartAt_target hzU]
  refine (memLpLocM_iff.1 hU ⟨z, hzU⟩).congr fun w hw ↦ ?_
  simp only [Function.comp_apply, U.extend_restr_chartAt_symm_apply hzU hw]

/-- **Locality.** On a boundaryless `C¹` manifold, local `Lᵖ` membership is membership of the
restrictions to the open sets of some open cover. -/
theorem memLpLocM_iff_forall_exists_opens :
    MemLpLocM I p u ↔ ∀ x : M, ∃ U : Opens M, x ∈ U ∧ MemLpLocM I p (u ∘ ((↑) : U → M)) :=
  ⟨fun hu _ ↦ ⟨⊤, trivial, hu.comp_subtypeVal ⊤⟩, memLpLocM_of_forall_exists_opens⟩

/-- **Sheaf property.** On a boundaryless `C¹` manifold covered by open sets `U i`, a function is
locally `Lᵖ` exactly when each restriction is. -/
theorem memLpLocM_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    MemLpLocM I p u ↔ ∀ i, MemLpLocM I p (u ∘ ((↑) : U i → M)) := by
  refine ⟨fun hu i ↦ hu.comp_subtypeVal (U i), fun h ↦ memLpLocM_of_forall_exists_opens
    fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.symm ▸ Opens.mem_top x : x ∈ iSup U)
  exact ⟨U i, hi, h i⟩

end TauCeti
