/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction
public import TauCeti.Topology.Retraction.InwardFlow

/-!
# Inward flow from a boundary collar

A collar of the frontier `∂L` inside a compact closed subset `L` of a Hausdorff space pushes `L`
into its interior. This file constructs `TauCeti.InwardFlowData L` from such a collar, reusing the
collar push from `TauCeti.Geometry.Manifold.Boundary.Collar.Retraction` (in particular
`IsCollar.push`, `IsCollar.push_zero`, `IsCollar.push_one_notMem_range` and the weighted-push
continuity theorem with constant cutoff `1`, as in `IsCollar.complHomotopyEquiv`).

## Main results

* `TauCeti.inwardFlowDataOfCollar`: a collar of `frontier L` inside `L` produces `InwardFlowData L`.
* `TauCeti.nonempty_inwardFlowData_of_isCollared_frontier`: the corresponding existence statement.
-/

public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-- **B1 collar deformation gives `InwardFlowData L`.** Let `L` be a compact closed subset of a
Hausdorff space `X`, and suppose `Set.inclusion hLclosed.frontier_subset : frontier L → L` has a
collar `c` inside `L`: an open embedding `c : frontier L × [0,1) → L` with zero slice the inclusion
of `frontier L`. Then the inward push along the collar defines an inward flow on `L`. -/
noncomputable def inwardFlowDataOfCollar {X : Type*} [TopologicalSpace X] [T2Space X] {L : Set X}
    (hLcompact : IsCompact L) (hLclosed : IsClosed L)
    (hcol : IsCollared (Set.inclusion hLclosed.frontier_subset)) : InwardFlowData L := by
  classical
  let f : ↥(frontier L) → ↥L := Set.inclusion hLclosed.frontier_subset
  let c : ↥(frontier L) × Ico (0 : ℝ) 1 → ↥L :=
    Classical.choose ((isCollared_iff).1 hcol)
  have hc : IsCollar f c :=
    Classical.choose_spec ((isCollared_iff).1 hcol)
  haveI : CompactSpace ↥(frontier L) :=
    isCompact_iff_compactSpace.mp
      (hLcompact.of_isClosed_subset (isClosed_frontier (s := L))
        (by simpa [hLclosed.closure_eq] using frontier_subset_closure (s := L)))
  have hrange : range f = {y : ↥L | (y : X) ∈ frontier L} := by
    ext y
    simp [f, Set.range_inclusion]
  -- A point of `L` lies in `interior L` exactly when it is not in `range f = frontier L`.
  have hinter : ∀ y : ↥L, (y : X) ∈ interior L ↔ y ∉ range f := by
    intro y
    rw [mem_interior_iff_notMem_frontier y.property, hrange]
    simp
  have hpush_one_mem : ∀ x : ↥L, ((IsCollar.push c (1, x) : ↥L) : X) ∈ interior L :=
    fun x => (hinter (IsCollar.push c (1, x))).mpr (hc.push_one_notMem_range x)
  have hcontPush : Continuous (IsCollar.push c) := by
    have hcont : Continuous (IsCollar.weightedPush (c := c) (ContinuousMap.const ↥L 1)) :=
      hc.continuous_weightedPush (ContinuousMap.const ↥L 1)
        (hc.isCompact_image_le (by norm_num : (1 : ℝ) / 2 < 1)).isClosed (image_subset_range _ _)
        (fun s x hx => by simpa [IsCollar.weightedPush] using hc.push_of_notMem_image s hx)
    have heq : IsCollar.push c = IsCollar.weightedPush (c := c) (ContinuousMap.const ↥L 1) := by
      funext q
      simp [IsCollar.weightedPush]
    rw [heq]
    exact hcont
  let pushMap : C(↥L, ↥(interior L)) :=
    ⟨fun x => ⟨((IsCollar.push c (1, x) : ↥L) : X), hpush_one_mem x⟩,
      (continuous_subtypeVal.comp (hcontPush.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let hom : ContinuousMap.Homotopy (ContinuousMap.id ↥L)
      ((ContinuousMap.inclusion interior_subset).comp pushMap) :=
    { toFun := fun p => IsCollar.push c (p.1, p.2)
      continuous_toFun := hcontPush.comp (continuous_fst.prodMk continuous_snd)
      map_zero_left := fun x => hc.push_zero x
      map_one_left := fun x => Subtype.ext rfl }
  refine ⟨pushMap, hom, ?_⟩
  intro x t hx
  change ((IsCollar.push c (t, x) : ↥L) : X) ∈ interior L
  exact (hinter (IsCollar.push c (t, x))).mpr
    (hc.push_notMem_range t ((hinter x).mp hx))

/-- The `Nonempty` form of `inwardFlowDataOfCollar`. -/
theorem nonempty_inwardFlowData_of_isCollared_frontier {X : Type*} [TopologicalSpace X]
    [T2Space X] {L : Set X} (hLcompact : IsCompact L) (hLclosed : IsClosed L)
    (hcol : IsCollared (Set.inclusion hLclosed.frontier_subset)) :
    Nonempty (InwardFlowData L) :=
  ⟨inwardFlowDataOfCollar hLcompact hLclosed hcol⟩

end TauCeti

end

end
