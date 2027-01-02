/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Genus
public import TauCeti.Combinatorics.CombinatorialMap.Dual

/-!
# Contracting an edge of a combinatorial map

Let `M` be a combinatorial map on a finite type of darts, connected or not, and let `r` be a dart.
*Contracting the edge* of `r` removes the darts `r` and `α r` from the boundary walks of the faces:
the remaining darts keep their edges, and the face permutation goes to the next remaining dart of
the face (`TauCeti.CombinatorialMap.contractEdge`). Equivalently, contraction is deletion in the
dual map (`TauCeti.CombinatorialMap.dual_contractEdge`).

If the edge is not a loop, that is, if `r` and `α r` start at different vertices, then these two
vertices are merged. The rotation at the merged vertex runs through the darts after `r`, in the
cyclic order at the vertex of `r`, and then through the darts after `α r`, in the cyclic order at
the vertex of `α r`: it is the first return of `σ τ` to the remaining darts, where `τ` exchanges
`r` and `α r` (`TauCeti.CombinatorialMap.coe_contractEdge_σ_apply`). The other vertices, the
faces and the connected components are kept, and so is the total genus. The only exception is an
edge both of whose ends have degree `1`. It is a whole component of the map, and this component
disappears with its two vertices and its face, because maps have no isolated vertices.

Contracting a loop cuts its vertex into two portions, either of which can be empty, as deleting an
edge with the same face on both sides cuts this face. The statements that assume
`M.vertexOf r ≠ M.vertexOf (M.α r)` exclude this case.

`TauCeti.Combinatorics.RibbonGraph.Contraction` contracts edges of ribbon graphs on a fixed type of
darts: there the two darts of a contracted edge stay, as fixed points of the edge involution. Here
they are removed, so that the contraction is again a combinatorial map.

## Main definitions

* `TauCeti.CombinatorialMap.contractEdge`: the map after contracting the edge of a dart.

## Main statements

* `TauCeti.CombinatorialMap.coe_contractEdge_α_apply`,
  `TauCeti.CombinatorialMap.coe_contractEdge_σ_apply`,
  `TauCeti.CombinatorialMap.coe_contractEdge_facePerm_apply`: the permutations of the contraction.
  By `TauCeti.CombinatorialMap.eq_contractEdge_iff`, the first two determine it.
* `TauCeti.CombinatorialMap.faceOf_contractEdge_eq_iff`,
  `TauCeti.CombinatorialMap.edgeCount_contractEdge_add_one`: contraction keeps the faces of the
  remaining darts and removes one edge.

If the edge is not a loop:

* `TauCeti.CombinatorialMap.vertexOf_contractEdge_eq_iff`: the remaining darts at its two ends
  start at the same vertex, and no other vertices are merged.
* `TauCeti.CombinatorialMap.vertexDegree_contractEdge_add_two`: if a dart remains at one of the two
  ends, then the degree of the merged vertex is the sum of the two degrees minus `2`.
* `TauCeti.CombinatorialMap.vertexCount_contractEdge_add_one`,
  `TauCeti.CombinatorialMap.faceCount_contractEdge`: unless both ends have degree `1`, there is one
  vertex fewer and there are as many faces.
* `TauCeti.CombinatorialMap.componentOf_contractEdge_eq_iff`: the remaining darts have the same
  components.
* `TauCeti.CombinatorialMap.totalGenus_contractEdge`: the total genus does not change.
* `TauCeti.CombinatorialMap.IsConnected.contractEdge`,
  `TauCeti.CombinatorialMap.IsPlanar.contractEdge`: a connected or planar map stays so if another
  edge remains.

If the edge is a whole component of the map, a loop or not:

* `TauCeti.CombinatorialMap.card_connectedComponent_contractEdge_add_one_of_σ_mem`,
  `TauCeti.CombinatorialMap.eulerChar_contractEdge_add_two_of_σ_mem`: contraction removes one
  component and lowers the Euler characteristic by two.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004 (§3 for the dual
  rotation, §4 for the deletion of an edge).
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D] (M : CombinatorialMap D) (r : D)

/-- The map obtained from a map on a finite type of darts by *contracting the edge* of the dart `r`:
its darts are those other than `r` and `α r`, and its face permutation goes to the next remaining
dart of the face. It is defined as the dual of the deletion of this edge in the dual map. If the
edge is not a loop, then the remaining darts at its two ends form one vertex; if no darts remain
there, then the edge is a whole component, and this component disappears. -/
noncomputable def contractEdge : CombinatorialMap ({r, M.α r}ᶜ : Set D) :=
  ((M.dual.deleteEdge r).transport (Set.equivOfEq (by rw [dual_α]))).dual

/-- **Contraction is deletion in the dual map.** -/
theorem dual_contractEdge : (M.contractEdge r).dual =
    (M.dual.deleteEdge r).transport (Set.equivOfEq (by rw [dual_α])) :=
  dual_dual _

variable {M r}

/-! ### The edge involution, the boundary walks and the rotation -/

/-- The edge involution after contracting an edge is the restriction of the edge involution. -/
@[simp]
theorem coe_contractEdge_α_apply (d : ({r, M.α r}ᶜ : Set D)) :
    ((M.contractEdge r).α d : D) = M.α d := by
  simp [contractEdge]

/-- The face permutation after contracting the edge of `r` is the first return of the face
permutation to the darts other than `r` and `α r`. -/
theorem coe_contractEdge_facePerm_apply (d : ({r, M.α r}ᶜ : Set D)) :
    ((M.contractEdge r).facePerm d : D) = inducedMap M.facePerm {r, M.α r}ᶜ d := by
  rw [← dual_σ, dual_contractEdge]
  simp [coe_deleteEdge_σ_apply]

omit [Finite D] in
/-- At the remaining darts, `σ τ` agrees with the rotation, where `τ` exchanges `r` and `α r`. -/
private theorem σ_mul_swap_apply [DecidableEq D] (d : ({r, M.α r}ᶜ : Set D)) :
    (M.σ * swap r (M.α r)) d = M.σ d := by
  have hd : (d : D) ≠ r ∧ (d : D) ≠ M.α r := not_or.1 d.property
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hd.1 hd.2]

/-- **The rotation after contracting an edge.** It is the first return to the remaining darts of
`σ τ`, where `τ` exchanges `r` and `α r`. If the edge is not a loop, then `σ τ` joins the cyclic
orders of the darts at its two ends. -/
theorem coe_contractEdge_σ_apply [DecidableEq D] (d : ({r, M.α r}ᶜ : Set D)) :
    ((M.contractEdge r).σ d : D) = inducedMap (M.σ * swap r (M.α r)) {r, M.α r}ᶜ d := by
  rw [← facePerm_dual, facePerm_apply, dual_σ, coe_contractEdge_facePerm_apply, dual_α,
    coe_contractEdge_α_apply]
  refine Set.EqOn.inducedMap_eq_inducedMap ?_ ?_ ?_
  · rw [compl_compl]
    rintro _ (rfl | rfl) <;> simp
  · rw [σ_mul_swap_apply, facePerm_apply, α_α]
  · exact positiveReturnTime_ne_top_of_mem_periodicPts (M.facePerm.injective.mem_periodicPts _)
      (M.mapsTo_α_compl_pair r d.property)

/-- **The contraction is determined by its edge involution and its rotation.** -/
theorem eq_contractEdge_iff [DecidableEq D] {N : CombinatorialMap ({r, M.α r}ᶜ : Set D)} :
    N = M.contractEdge r ↔ ∀ d, (N.α d : D) = M.α d ∧
      (N.σ d : D) = inducedMap (M.σ * swap r (M.α r)) {r, M.α r}ᶜ d := by
  refine ⟨?_, fun h ↦ CombinatorialMap.ext (Equiv.ext fun d ↦ Subtype.ext ?_)
    (Equiv.ext fun d ↦ Subtype.ext ?_)⟩
  · rintro rfl d
    exact ⟨coe_contractEdge_α_apply d, coe_contractEdge_σ_apply d⟩
  · rw [(h d).2, coe_contractEdge_σ_apply]
  · rw [(h d).1, coe_contractEdge_α_apply]

/-- Contracting the edge of `r` does not change the rotation at a dart `d` if `σ d` remains. -/
theorem coe_contractEdge_σ_of_mem {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.σ d ∈ ({r, M.α r}ᶜ : Set D)) : ((M.contractEdge r).σ d : D) = M.σ d := by
  classical
  have hσ := σ_mul_swap_apply d
  rw [coe_contractEdge_σ_apply, inducedMap_of_apply_mem (hσ.symm ▸ h), hσ]

/-- **The rotation at the contracted edge.** After contracting the edge of `r`, the dart that
preceded `r` around its vertex is followed by the dart after `α r` around the other end. If `α r` is
the only dart at its vertex, then it is followed by the dart after `r`. -/
theorem coe_contractEdge_σ_of_eq [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)} (h : M.σ d = r) :
    ((M.contractEdge r).σ d : D) = if M.σ (M.α r) = M.α r then M.σ r else M.σ (M.α r) := by
  have hd : (d : D) ≠ r ∧ (d : D) ≠ M.α r := not_or.1 d.property
  rw [coe_contractEdge_σ_apply, (M.σ * swap r (M.α r)).injective.inducedMap_compl_pair_of_apply_eq
    hd.2 ((σ_mul_swap_apply d).trans h)]
  simp

/-- **The rotation at the contracted edge.** After contracting the edge of `r`, the dart that
preceded `α r` around its vertex is followed by the dart after `r` around the other end. If `r` is
the only dart at its vertex, then it is followed by the dart after `α r`. -/
theorem coe_contractEdge_σ_of_eq_α [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.σ d = M.α r) :
    ((M.contractEdge r).σ d : D) = if M.σ r = r then M.σ (M.α r) else M.σ r := by
  have hd : (d : D) ≠ r ∧ (d : D) ≠ M.α r := not_or.1 d.property
  have hσ := (M.σ * swap r (M.α r)).injective.inducedMap_compl_pair_of_apply_eq hd.1
    ((σ_mul_swap_apply d).trans h)
  rw [pair_comm, ← coe_contractEdge_σ_apply] at hσ
  simpa using hσ

/-- Contracting the edge of `r` does not change the dart after `d` in its face if this dart
remains. -/
theorem coe_contractEdge_facePerm_of_mem {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d ∈ ({r, M.α r}ᶜ : Set D)) :
    ((M.contractEdge r).facePerm d : D) = M.facePerm d := by
  rw [coe_contractEdge_facePerm_apply, inducedMap_of_apply_mem h]

/-- After contracting the edge of `r`, the boundary walk from a dart `d` that is followed by `r`
skips `r`, and also `α r` if this dart follows `r`. -/
theorem coe_contractEdge_facePerm_of_eq [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d = r) : ((M.contractEdge r).facePerm d : D) =
      if M.facePerm r = M.α r then M.facePerm (M.α r) else M.facePerm r := by
  have hd : (d : D) ≠ r ∧ (d : D) ≠ M.α r := not_or.1 d.property
  rw [coe_contractEdge_facePerm_apply,
    M.facePerm.injective.inducedMap_compl_pair_of_apply_eq hd.2 h]

/-- After contracting the edge of `r`, the boundary walk from a dart `d` that is followed by `α r`
skips `α r`, and also `r` if this dart follows `α r`. -/
theorem coe_contractEdge_facePerm_of_eq_α [DecidableEq D] {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.facePerm d = M.α r) : ((M.contractEdge r).facePerm d : D) =
      if M.facePerm (M.α r) = r then M.facePerm r else M.facePerm (M.α r) := by
  have hd : (d : D) ≠ r ∧ (d : D) ≠ M.α r := not_or.1 d.property
  have hφ := M.facePerm.injective.inducedMap_compl_pair_of_apply_eq hd.1 h
  rwa [pair_comm, ← coe_contractEdge_facePerm_apply] at hφ

/-! ### Edges, faces and vertices -/

/-- Two remaining darts lie on the same edge after contracting an edge iff they did before. -/
@[simp]
theorem edgeOf_contractEdge_eq_iff {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.contractEdge r).edgeOf d = (M.contractEdge r).edgeOf d' ↔ M.edgeOf d = M.edgeOf d' := by
  rw [← edgeOf_dual_eq_iff, dual_contractEdge]
  simp

/-- **Contracting an edge keeps the faces**: two remaining darts lie in the same face after
contracting an edge iff they did before. -/
@[simp]
theorem faceOf_contractEdge_eq_iff {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.contractEdge r).faceOf d = (M.contractEdge r).faceOf d' ↔ M.faceOf d = M.faceOf d' := by
  rw [← vertexOf_dual_eq_iff, dual_contractEdge]
  simp

/-- **Contracting an edge that is not a loop merges its two ends**: two remaining darts start at the
same vertex after the contraction iff they did before or each of them started at an end of the edge.
If no darts remain at the two ends, then both ends disappear. -/
theorem vertexOf_contractEdge_eq_iff (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.contractEdge r).vertexOf d = (M.contractEdge r).vertexOf d' ↔
      M.vertexOf d = M.vertexOf d' ∨
        (M.vertexOf d = M.vertexOf r ∨ M.vertexOf d = M.vertexOf (M.α r)) ∧
          (M.vertexOf d' = M.vertexOf r ∨ M.vertexOf d' = M.vertexOf (M.α r)) := by
  rw [← faceOf_dual_eq_iff, dual_contractEdge, faceOf_transport_eq_iff,
    faceOf_deleteEdge_eq_iff (by simpa using hr)]
  simp

/-- Contracting the edge of `r` does not change a vertex that is not an end of this edge. -/
theorem vertexOf_contractEdge_eq_iff_of_ne {d d' : ({r, M.α r}ᶜ : Set D)}
    (h : M.vertexOf d ≠ M.vertexOf r) (h' : M.vertexOf d ≠ M.vertexOf (M.α r)) :
    (M.contractEdge r).vertexOf d = (M.contractEdge r).vertexOf d' ↔
      M.vertexOf d = M.vertexOf d' := by
  rw [← faceOf_dual_eq_iff, dual_contractEdge, faceOf_transport_eq_iff,
    faceOf_deleteEdge_eq_iff_of_ne (by simpa using h) (by simpa using h')]
  simp

/-- **The degree of the merged vertex.** Contract an edge that is not a loop. If a dart `d` at one
of its two ends remains, then the degree of the new vertex of `d` is the sum of the degrees of these
ends minus `2`. -/
theorem vertexDegree_contractEdge_add_two (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    {d : ({r, M.α r}ᶜ : Set D)}
    (hd : M.vertexOf d = M.vertexOf r ∨ M.vertexOf d = M.vertexOf (M.α r)) :
    (M.contractEdge r).vertexDegree d + 2 = M.vertexDegree r + M.vertexDegree (M.α r) := by
  rw [← faceDegree_dual, dual_contractEdge, faceDegree_transport,
    faceDegree_deleteEdge_add_two (by simpa using hr) (by simpa using hd)]
  simp

/-- Contracting the edge of `r` does not change the degree of a vertex that is not an end of this
edge. -/
theorem vertexDegree_contractEdge_of_ne {d : ({r, M.α r}ᶜ : Set D)}
    (h : M.vertexOf d ≠ M.vertexOf r) (h' : M.vertexOf d ≠ M.vertexOf (M.α r)) :
    (M.contractEdge r).vertexDegree d = M.vertexDegree d := by
  rw [← faceDegree_dual, dual_contractEdge, faceDegree_transport,
    faceDegree_deleteEdge_of_ne (by simpa using h) (by simpa using h')]
  simp

/-! ### Counts -/

variable (M r) in
/-- Contracting an edge removes one edge. -/
theorem edgeCount_contractEdge_add_one : (M.contractEdge r).edgeCount + 1 = M.edgeCount := by
  rw [← edgeCount_dual, dual_contractEdge, edgeCount_transport, edgeCount_deleteEdge_add_one,
    edgeCount_dual]

omit [Finite D] in
/-- If the edge of `r` is not a loop, then a dart other than `r` and `α r` lies in the face of `r`,
unless both ends of the edge have degree `1`. -/
private theorem exists_vertexOf_dual_eq (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    (h : ¬ (M.σ r = r ∧ M.σ (M.α r) = M.α r)) :
    ∃ d : ({r, M.dual.α r}ᶜ : Set D), M.dual.vertexOf d = M.dual.vertexOf r := by
  by_contra hv
  have hσ := σ_eq_α_and_σ_α_eq_of_not_exists_vertexOf_eq (by simpa using hr) hv
  exact h (by simpa [and_comm] using hσ)

/-- **Contracting an edge that is not a loop removes one vertex**, unless both ends of the edge have
degree `1`. -/
theorem vertexCount_contractEdge_add_one (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    (h : ¬ (M.σ r = r ∧ M.σ (M.α r) = M.α r)) :
    (M.contractEdge r).vertexCount + 1 = M.vertexCount := by
  rw [← faceCount_dual, dual_contractEdge, faceCount_transport,
    faceCount_deleteEdge_add_one (by simpa using hr) (exists_vertexOf_dual_eq hr h), faceCount_dual]

/-- **Contracting an edge that is not a loop keeps the number of faces**, unless both ends of the
edge have degree `1`. -/
theorem faceCount_contractEdge (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    (h : ¬ (M.σ r = r ∧ M.σ (M.α r) = M.α r)) :
    (M.contractEdge r).faceCount = M.faceCount := by
  have hv := exists_vertexOf_dual_eq hr h
  rw [← vertexCount_dual, dual_contractEdge, vertexCount_transport,
    vertexCount_deleteEdge hv (exists_vertexOf_eq_α_of_faceOf_ne (by simpa using hr) hv),
    vertexCount_dual]

/-- Contracting an edge that is not a loop keeps the number of connected components, unless both
ends of the edge have degree `1`. -/
theorem card_connectedComponent_contractEdge (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    (h : ¬ (M.σ r = r ∧ M.σ (M.α r) = M.α r)) :
    Nat.card (M.contractEdge r).ConnectedComponent = Nat.card M.ConnectedComponent := by
  rw [← card_connectedComponent_dual, dual_contractEdge, card_connectedComponent_transport,
    card_connectedComponent_deleteEdge (by simpa using hr) (exists_vertexOf_dual_eq hr h),
    card_connectedComponent_dual]

/-- **Contracting an edge that is not a loop preserves the Euler characteristic**, unless both ends
of the edge have degree `1`. -/
theorem eulerChar_contractEdge (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    (h : ¬ (M.σ r = r ∧ M.σ (M.α r) = M.α r)) :
    (M.contractEdge r).eulerChar = M.eulerChar := by
  rw [← eulerChar_dual, dual_contractEdge, eulerChar_transport,
    eulerChar_deleteEdge (by simpa using hr) (exists_vertexOf_dual_eq hr h), eulerChar_dual]

/-- Contracting an edge that is not a loop preserves the genus, unless both ends of the edge have
degree `1`. -/
theorem genus_contractEdge (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    (h : ¬ (M.σ r = r ∧ M.σ (M.α r) = M.α r)) :
    (M.contractEdge r).genus = M.genus := by
  rw [genus_eq_toNat, genus_eq_toNat, eulerChar_contractEdge hr h]

/-! ### A component with one edge

If `σ` sends `r` and `α r` to `r` or `α r`, then their edge is a component of the map, and
contracting it removes this component. The edge has two ends of degree `1` if `σ` fixes `r` and
`α r`, and it is a loop if `σ` exchanges them. -/

/-- Contracting a component with one edge and two vertices removes both vertices. -/
theorem vertexCount_contractEdge_add_two_of_σ_eq (h : M.σ r = r) (h' : M.σ (M.α r) = M.α r) :
    (M.contractEdge r).vertexCount + 2 = M.vertexCount := by
  rw [← faceCount_dual, dual_contractEdge, faceCount_transport,
    faceCount_deleteEdge_add_two_of_σ_eq_α_of_σ_α_eq (by simpa using h') (by simpa using h),
    faceCount_dual]

/-- Contracting a component with one edge and two vertices removes its face. -/
theorem faceCount_contractEdge_add_one_of_σ_eq (h : M.σ r = r) (h' : M.σ (M.α r) = M.α r) :
    (M.contractEdge r).faceCount + 1 = M.faceCount := by
  rw [← vertexCount_dual, dual_contractEdge, vertexCount_transport,
    vertexCount_deleteEdge_add_one_of_σ_eq_α_of_σ_α_eq (by simpa using h') (by simpa using h),
    vertexCount_dual]

/-- Contracting a component with one edge, a loop or not, removes one component. -/
theorem card_connectedComponent_contractEdge_add_one_of_σ_mem
    (h : M.σ r ∈ ({r, M.α r} : Set D)) (h' : M.σ (M.α r) ∈ ({r, M.α r} : Set D)) :
    Nat.card (M.contractEdge r).ConnectedComponent + 1 = Nat.card M.ConnectedComponent := by
  rw [← card_connectedComponent_dual, dual_contractEdge, card_connectedComponent_transport,
    card_connectedComponent_deleteEdge_add_one_of_σ_mem (by simpa using h') (by simpa using h),
    card_connectedComponent_dual]

/-- Contracting a component with one edge, a loop or not, lowers the Euler characteristic by two. -/
theorem eulerChar_contractEdge_add_two_of_σ_mem
    (h : M.σ r ∈ ({r, M.α r} : Set D)) (h' : M.σ (M.α r) ∈ ({r, M.α r} : Set D)) :
    (M.contractEdge r).eulerChar + 2 = M.eulerChar := by
  classical
  rw [← eulerChar_dual, dual_contractEdge, eulerChar_transport, ← M.eulerChar_dual]
  obtain hr | hr : M.σ r = r ∨ M.σ r = M.α r := h
  · have hα : M.σ (M.α r) = M.α r :=
      h'.resolve_left fun e ↦ M.α_free r (M.σ.injective (e.trans hr.symm))
    exact eulerChar_deleteEdge_add_two_of_σ_eq_α_of_σ_α_eq (by simpa using hα) (by simpa using hr)
  · have hα : M.σ (M.α r) = r :=
      h'.resolve_right fun e ↦ M.α_free r (M.σ.injective (e.trans hr.symm))
    have hv : M.vertexOf r = M.vertexOf (M.α r) := by rw [← hr, vertexOf_σ]
    have hχ := eulerChar_deleteEdge_add (M := M.dual) (r := r) (by simpa using hv)
    simp only [dual_σ, dual_α, facePerm_apply, α_α, hr, hα, ite_true] at hχ
    omega

/-! ### Components, total genus and planarity -/

/-- **Contracting an edge that is not a loop keeps the connected components**: two remaining darts
lie in the same component after the contraction iff they did before. -/
theorem componentOf_contractEdge_eq_iff (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    {d d' : ({r, M.α r}ᶜ : Set D)} :
    (M.contractEdge r).componentOf d = (M.contractEdge r).componentOf d' ↔
      M.componentOf d = M.componentOf d' := by
  rw [← componentOf_dual_eq_iff, dual_contractEdge, componentOf_transport_eq_iff,
    componentOf_deleteEdge_eq_iff (by simpa using hr)]
  simp

/-- **Contracting an edge that is not a loop preserves the total genus**, also when both ends of the
edge have degree `1`. -/
theorem totalGenus_contractEdge (hr : M.vertexOf r ≠ M.vertexOf (M.α r)) :
    (M.contractEdge r).totalGenus = M.totalGenus := by
  rw [← totalGenus_dual, dual_contractEdge, totalGenus_transport,
    totalGenus_deleteEdge (by simpa using hr), totalGenus_dual]

/-- Contracting an edge that is not a loop keeps a connected map connected, if the map has another
edge. -/
theorem IsConnected.contractEdge (hM : M.IsConnected) (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.contractEdge r).IsConnected :=
  (isConnected_iff_componentOf_eq _).2 ⟨inferInstance, fun d d' ↦
    (componentOf_contractEdge_eq_iff hr).2 (hM.componentOf_eq d d')⟩

/-- **Contracting an edge of a planar map that is not a loop gives a planar map**, if the map has
another edge. -/
theorem IsPlanar.contractEdge (hM : M.IsPlanar) (hr : M.vertexOf r ≠ M.vertexOf (M.α r))
    [Nonempty ({r, M.α r}ᶜ : Set D)] : (M.contractEdge r).IsPlanar := by
  have hN := hM.isConnected.contractEdge hr
  rw [isPlanar_iff_genus_eq_zero, ← hN.totalGenus_eq_genus, totalGenus_contractEdge hr,
    hM.isConnected.totalGenus_eq_genus]
  exact ⟨hN, hM.genus_eq_zero⟩

end CombinatorialMap

end TauCeti
