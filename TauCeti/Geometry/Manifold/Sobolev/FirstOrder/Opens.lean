/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Restriction and locality of first-order local Sobolev functions on a manifold

A member `u` of `W^{1,p}_loc(M; F)` (`TauCeti.MemW1pLocM`) restricts to a member of
`W^{1,p}_loc(U; F)` on every open subset `U`, for the charts that `U` inherits from `M`
(`TauCeti.MemW1pLocM.comp_subtypeVal`): the inherited chart targets are open subsets of the
ambient ones, on which the representatives agree. Conversely, on a boundaryless `C¹` manifold,
membership is local: it holds when it holds on the open sets of some cover
(`TauCeti.memW1pLocM_of_forall_exists_opens`, `TauCeti.memW1pLocM_iff_of_iSup_eq_top`). The
proof reads the restriction near a point in the restricted chart `(chartAt H z).restr U`, which
lies in the maximal atlas of `M` and has the target of the inherited chart
(`TopologicalSpace.Opens.extend_restr_chartAt_target`), and then uses the independence of the
atlas (`TauCeti.memW1pLoc_extend_of_forall_exists`).

These are the restriction and locality properties of `SobolevMapsBetweenManifolds` §4.1.

## Main results

* `TauCeti.MemW1pLocM.comp_subtypeVal`: restriction to an open subset.
* `TauCeti.memW1pLocM_iff_forall_exists_opens`, `TauCeti.memW1pLocM_iff_of_iSup_eq_top`:
  locality on boundaryless `C¹` manifolds.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : M → F}

/-- The restriction of a member of `W^{1,p}_loc(M; F)` to an open subset `U` is a member of
`W^{1,p}_loc(U; F)`, for the charts that `U` inherits from `M`. -/
theorem MemW1pLocM.comp_subtypeVal [OpensMeasurableSpace E] (hu : MemW1pLocM I p u)
    (U : Opens M) : MemW1pLocM I p (u ∘ ((↑) : U → M)) := by
  refine memW1pLocM_iff.2 fun x ↦ ?_
  refine (memW1pLocM_iff.1 hu x).congr_mono (fun y hy ↦ ?_)
    (interior_mono (U.extChartAt_target_subset x))
  simp only [Function.comp_apply, U.coe_extChartAt_symm_apply x (interior_subset hy)]

omit [MeasureSpace E] in
/-- The chart `chartAt H z` restricted to an open set `U ∋ z` has the same extended target as the
chart at `z` that `U` inherits from `M`. -/
theorem _root_.TopologicalSpace.Opens.extend_restr_chartAt_target (U : Opens M) {z : M}
    (hzU : z ∈ U) :
    (((chartAt H z).restr U).extend I).target = (extChartAt I (⟨z, hzU⟩ : U)).target := by
  rw [U.extChartAt_target_eq]
  ext w
  simp [U.isOpen.interior_eq, and_assoc, and_comm, and_left_comm]

/-- **Locality.** On a boundaryless `C¹` manifold, a function is in `W^{1,p}_loc(M; F)` when every
point has an open neighbourhood `U` on which its restriction is in `W^{1,p}_loc(U; F)`. -/
theorem memW1pLocM_of_forall_exists_opens [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [CompleteSpace F]
    [IsManifold I 1 M]
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ MemW1pLocM I p (u ∘ ((↑) : U → M))) :
    MemW1pLocM I p u := by
  refine memW1pLocM_iff_of_boundaryless.2 fun x ↦
    memW1pLoc_extend_of_forall_exists (IsManifold.chart_mem_maximalAtlas x) fun z _ ↦ ?_
  obtain ⟨U, hzU, hU⟩ := h z
  refine ⟨(chartAt H z).restr U,
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas z) U.isOpen,
    by simp [U.isOpen.interior_eq, hzU], ?_⟩
  have hz := memW1pLocM_iff_of_boundaryless.1 hU ⟨z, hzU⟩
  have hΩ : (⟨(((chartAt H z).restr U).extend I).target,
      ((chartAt H z).restr U).isOpen_extend_target⟩ : Opens E) =
      ⟨(extChartAt I (⟨z, hzU⟩ : U)).target, isOpen_extChartAt_target _⟩ :=
    Opens.ext (U.extend_restr_chartAt_target hzU)
  rw [hΩ]
  refine hz.congr fun w hw ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    U.coe_extChartAt_symm_apply _ hw]
  rfl

/-- **Locality.** On a boundaryless `C¹` manifold, `W^{1,p}_loc(M; F)` membership is membership of
the restrictions to the open sets of some open cover. -/
theorem memW1pLocM_iff_forall_exists_opens [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [CompleteSpace F]
    [IsManifold I 1 M] :
    MemW1pLocM I p u ↔ ∀ x : M, ∃ U : Opens M, x ∈ U ∧ MemW1pLocM I p (u ∘ ((↑) : U → M)) :=
  ⟨fun hu _ ↦ ⟨⊤, trivial, hu.comp_subtypeVal ⊤⟩, memW1pLocM_of_forall_exists_opens⟩

/-- **Sheaf property.** On a boundaryless `C¹` manifold covered by open sets `U i`, a function is in
`W^{1,p}_loc(M; F)` exactly when each restriction is in `W^{1,p}_loc(U i; F)`. -/
theorem memW1pLocM_iff_of_iSup_eq_top [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [CompleteSpace F]
    [IsManifold I 1 M] {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    MemW1pLocM I p u ↔ ∀ i, MemW1pLocM I p (u ∘ ((↑) : U i → M)) := by
  refine ⟨fun hu i ↦ hu.comp_subtypeVal (U i), fun h ↦ memW1pLocM_of_forall_exists_opens
    fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.symm ▸ Opens.mem_top x : x ∈ iSup U)
  exact ⟨U i, hi, h i⟩

end TauCeti
