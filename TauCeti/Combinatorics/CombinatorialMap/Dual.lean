/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.PermutationTriple.BranchPoints
public import TauCeti.Combinatorics.PermutationTriple.Mirror
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import TauCeti.Combinatorics.Graph.Delete
import TauCeti.GroupTheory.Perm.Basic

/-!
# The dual of a combinatorial map

The *dual* of a combinatorial map `M` has the darts and the edge involution of `M`, and its
rotation is the face permutation `φ = σ α` of `M`. The faces of `M` are the vertices of the dual,
and since `φ α = σ` the vertices of `M` are the faces of the dual. Hence duality is an involution.
It exchanges the vertices with the faces, keeping their degrees, and it preserves the edges and
connectedness. When there are finitely many darts it also preserves the Euler characteristic, the
genus and planarity. A rooted map and its dual have the same root, since they have the same darts.

A path of the dual map goes from face to face of `M`, crossing an edge at each step. The file also
studies the relation between two faces that are joined by such a path without crossing a given set
of edges.

## Main definitions

* `TauCeti.CombinatorialMap.dual`: the dual map.
* `TauCeti.CombinatorialMap.dualVertexEquiv`, `TauCeti.CombinatorialMap.dualEdgeEquiv`,
  `TauCeti.CombinatorialMap.dualFaceEquiv`: the bijections from the vertices, edges and faces of a
  map to the faces, edges and vertices of its dual.
* `TauCeti.CombinatorialMap.DualReachableAvoiding`: two faces are joined by a path of the dual map
  that does not cross a given set of edges.

## Main statements

* `TauCeti.CombinatorialMap.dual_dual`: the dual of the dual is the map itself.
* `TauCeti.CombinatorialMap.vertexCount_dual`, `TauCeti.CombinatorialMap.faceCount_dual`,
  `TauCeti.CombinatorialMap.vertexDegree_dual`, `TauCeti.CombinatorialMap.faceDegree_dual`:
  duality exchanges the numbers and the degrees of the vertices and the faces.
* `TauCeti.CombinatorialMap.isConnected_dual_iff`,
  `TauCeti.CombinatorialMap.card_connectedComponent_dual`,
  `TauCeti.CombinatorialMap.eulerChar_dual`, `TauCeti.CombinatorialMap.genus_dual`,
  `TauCeti.CombinatorialMap.totalGenus_dual` and
  `TauCeti.CombinatorialMap.isPlanar_dual_iff` show that duality preserves connectedness,
  the component count and, for finite maps, the Euler characteristic, genus, total genus
  and planarity.
* `TauCeti.CombinatorialMap.toPermutationTriple_dual`: the triple of the dual is the mirror of the
  triple with the branch points `0` and `∞` exchanged.
* `TauCeti.CombinatorialMap.DualReachableAvoiding.apply_eq`: a function on the faces that takes the
  same value on the two sides of every edge outside `F` is constant along the paths avoiding `F`.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §3 (the dual
  rotation).
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-- The *dual* of a map: the same darts and edge involution, with the face permutation as
rotation. Its vertices are the faces of `M`, and its faces are the vertices of `M`. -/
def dual : CombinatorialMap D where
  σ := M.facePerm
  α := M.α
  α_involutive := M.α_involutive
  α_free := M.α_free

/-- The rotation of the dual is the face permutation. -/
@[simp]
theorem dual_σ : M.dual.σ = M.facePerm := (rfl)

/-- The edge involution of the dual is that of the map. -/
@[simp]
theorem dual_α : M.dual.α = M.α := (rfl)

/-- The face permutation of the dual is the rotation. -/
@[simp]
theorem facePerm_dual : M.dual.facePerm = M.σ := by
  ext d
  simp

/-- The dual of the dual is the map itself. -/
@[simp]
theorem dual_dual : M.dual.dual = M :=
  CombinatorialMap.ext (by simp) (by simp)

/-- Duality is an involution of the maps on a type of darts. -/
theorem dual_involutive : Function.Involutive (dual : CombinatorialMap D → CombinatorialMap D) :=
  dual_dual

/-- Two maps with the same dual are equal. -/
@[simp]
theorem dual_inj {M M' : CombinatorialMap D} : M.dual = M'.dual ↔ M = M' :=
  dual_involutive.injective.eq_iff

/-! ### Cells -/

/-- Two darts start at the same vertex of the dual iff they lie in the same face of the map. -/
@[simp]
theorem vertexOf_dual_eq_iff {d d' : D} :
    M.dual.vertexOf d = M.dual.vertexOf d' ↔ M.faceOf d = M.faceOf d' := by
  rw [vertexOf_eq_vertexOf_iff, faceOf_eq_faceOf_iff, dual_σ]

/-- Two darts give the same edge of the dual iff they give the same edge of the map. -/
@[simp]
theorem edgeOf_dual_eq_iff {d d' : D} :
    M.dual.edgeOf d = M.dual.edgeOf d' ↔ M.edgeOf d = M.edgeOf d' := by
  rw [edgeOf_eq_edgeOf_iff, edgeOf_eq_edgeOf_iff, dual_α]

/-- Two darts lie in the same face of the dual iff they start at the same vertex of the map. -/
@[simp]
theorem faceOf_dual_eq_iff {d d' : D} :
    M.dual.faceOf d = M.dual.faceOf d' ↔ M.vertexOf d = M.vertexOf d' := by
  rw [faceOf_eq_faceOf_iff, vertexOf_eq_vertexOf_iff, facePerm_dual]

/-- The vertices of a map are the faces of its dual. -/
def dualVertexEquiv : M.Vertex ≃ M.dual.Face :=
  Equiv.sameCycleQuotientCongr (Equiv.refl D) (by ext; simp)

/-- The edges of a map are the edges of its dual. -/
def dualEdgeEquiv : M.Edge ≃ M.dual.Edge :=
  Equiv.sameCycleQuotientCongr (Equiv.refl D) (by ext; simp)

/-- The faces of a map are the vertices of its dual. -/
def dualFaceEquiv : M.Face ≃ M.dual.Vertex :=
  Equiv.sameCycleQuotientCongr (Equiv.refl D) (by ext; simp)

/-- The vertex of a dart corresponds to the face of the dart in the dual. -/
@[simp]
theorem dualVertexEquiv_vertexOf (d : D) :
    M.dualVertexEquiv (M.vertexOf d) = M.dual.faceOf d := by
  rw [vertexOf_def, faceOf_def, dualVertexEquiv, Equiv.sameCycleQuotientCongr_mk, Equiv.refl_apply]

/-- The edge of a dart corresponds to the edge of the dart in the dual. -/
@[simp]
theorem dualEdgeEquiv_edgeOf (d : D) : M.dualEdgeEquiv (M.edgeOf d) = M.dual.edgeOf d := by
  rw [edgeOf_def, edgeOf_def, dualEdgeEquiv, Equiv.sameCycleQuotientCongr_mk, Equiv.refl_apply]

/-- The face of a dart corresponds to the vertex of the dart in the dual. -/
@[simp]
theorem dualFaceEquiv_faceOf (d : D) : M.dualFaceEquiv (M.faceOf d) = M.dual.vertexOf d := by
  rw [faceOf_def, vertexOf_def, dualFaceEquiv, Equiv.sameCycleQuotientCongr_mk, Equiv.refl_apply]

/-- The face of a dart in the dual corresponds to the vertex of the dart. -/
@[simp]
theorem dualVertexEquiv_symm_faceOf (d : D) :
    M.dualVertexEquiv.symm (M.dual.faceOf d) = M.vertexOf d := by
  rw [Equiv.symm_apply_eq, dualVertexEquiv_vertexOf]

/-- The edge of a dart in the dual corresponds to the edge of the dart. -/
@[simp]
theorem dualEdgeEquiv_symm_edgeOf (d : D) :
    M.dualEdgeEquiv.symm (M.dual.edgeOf d) = M.edgeOf d := by
  rw [Equiv.symm_apply_eq, dualEdgeEquiv_edgeOf]

/-- The vertex of a dart in the dual corresponds to the face of the dart. -/
@[simp]
theorem dualFaceEquiv_symm_vertexOf (d : D) :
    M.dualFaceEquiv.symm (M.dual.vertexOf d) = M.faceOf d := by
  rw [Equiv.symm_apply_eq, dualFaceEquiv_faceOf]

/-! ### Counts and degrees -/

/-- The dual has as many vertices as the map has faces. -/
@[simp]
theorem vertexCount_dual : M.dual.vertexCount = M.faceCount := by
  rw [vertexCount_def, dual_σ, faceCount_def]

/-- The dual has as many edges as the map. -/
@[simp]
theorem edgeCount_dual : M.dual.edgeCount = M.edgeCount := by
  rw [edgeCount_def, dual_α, edgeCount_def]

/-- The dual has as many faces as the map has vertices. -/
@[simp]
theorem faceCount_dual : M.dual.faceCount = M.vertexCount := by
  rw [faceCount_def, facePerm_dual, vertexCount_def]

/-- The degree of the vertex of a dart in the dual is the degree of its face in the map. -/
@[simp]
theorem vertexDegree_dual (d : D) : M.dual.vertexDegree d = M.faceDegree d := by
  rw [vertexDegree_def, dual_σ, faceDegree_def]

/-- The degree of the face of a dart in the dual is the degree of its vertex in the map. -/
@[simp]
theorem faceDegree_dual (d : D) : M.dual.faceDegree d = M.vertexDegree d := by
  rw [faceDegree_def, facePerm_dual, vertexDegree_def]

/-! ### Connectedness, Euler characteristic and planarity -/

/-- A map and its dual have the same cartographic group. -/
@[simp]
theorem cartographicGroup_dual : M.dual.cartographicGroup = M.cartographicGroup := by
  have hle (N : CombinatorialMap D) : N.dual.cartographicGroup ≤ N.cartographicGroup := by
    simp [cartographicGroup_le_iff]
  exact (hle M).antisymm (by simpa using hle M.dual)

/-- The dual is connected iff the map is. -/
@[simp]
theorem isConnected_dual_iff : M.dual.IsConnected ↔ M.IsConnected := by
  rw [isConnected_iff, isConnected_iff, cartographicGroup_dual]

/-- Duality preserves the number of connected components. -/
@[simp]
theorem card_connectedComponent_dual :
    Nat.card M.dual.ConnectedComponent = Nat.card M.ConnectedComponent := by
  unfold ConnectedComponent
  rw [cartographicGroup_dual]

section Finite

variable [Finite D]

/-- Duality preserves the Euler characteristic. -/
@[simp]
theorem eulerChar_dual : M.dual.eulerChar = M.eulerChar := by
  simp only [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_dual,
    edgeCount_dual, faceCount_dual]
  ring

/-- Duality preserves the genus. -/
@[simp]
theorem genus_dual : M.dual.genus = M.genus := by
  rw [genus_eq_toNat, eulerChar_dual, genus_eq_toNat]

/-- Duality preserves the total genus. -/
@[simp]
theorem totalGenus_dual : M.dual.totalGenus = M.totalGenus := by
  simp only [totalGenus_def, card_connectedComponent_dual, eulerChar_dual]

/-- The dual is planar iff the map is. -/
@[simp]
theorem isPlanar_dual_iff : M.dual.IsPlanar ↔ M.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_dual_iff, eulerChar_dual]

end Finite

/-! ### Paths of faces that avoid a set of edges -/

/-- The faces `f` and `g` are joined by a path of the dual map that does not cross an edge of `F`:
the corresponding vertices of the dual are reachable from each other in its multigraph after the
edges of `F` are deleted. -/
def DualReachableAvoiding (F : Set M.Edge) (f g : M.Face) : Prop :=
  (M.dual.multigraph.deleteEdges (M.dualEdgeEquiv '' F)).Reachable
    (M.dualFaceEquiv f) (M.dualFaceEquiv g)

section DualReachableAvoiding

variable {M} {F : Set M.Edge} {f g k : M.Face}

/-- Two faces are joined by a path avoiding `F` iff the corresponding vertices of the dual are
reachable from each other when the edges of `F` are deleted. -/
theorem dualReachableAvoiding_iff_reachable :
    M.DualReachableAvoiding F f g ↔
      (M.dual.multigraph.deleteEdges (M.dualEdgeEquiv '' F)).Reachable
        (M.dualFaceEquiv f) (M.dualFaceEquiv g) := Iff.rfl

namespace DualReachableAvoiding

/-- Every face is joined to itself. -/
@[refl, simp]
protected theorem refl (F : Set M.Edge) (f : M.Face) : M.DualReachableAvoiding F f f :=
  Graph.Reachable.refl (by simp)

/-- Two paths of faces avoiding `F` can be composed. -/
@[trans]
protected theorem trans (h : M.DualReachableAvoiding F f g) (h' : M.DualReachableAvoiding F g k) :
    M.DualReachableAvoiding F f k :=
  Graph.Reachable.trans h h'

/-- A path of faces avoiding `F` can be reversed. -/
@[symm]
protected theorem symm (h : M.DualReachableAvoiding F f g) : M.DualReachableAvoiding F g f :=
  Graph.Reachable.symm h

/-- Two faces that are joined are joined to the same faces. -/
protected theorem congr_right (h : M.DualReachableAvoiding F f g) :
    M.DualReachableAvoiding F k f ↔ M.DualReachableAvoiding F k g :=
  ⟨fun h' ↦ h'.trans h, fun h' ↦ h'.trans h.symm⟩

/-- A path of faces that avoids a set of edges avoids every smaller set. -/
protected theorem anti {F' : Set M.Edge} (hF : F ⊆ F') (h : M.DualReachableAvoiding F' f g) :
    M.DualReachableAvoiding F f g :=
  Graph.Reachable.mono (Graph.deleteEdges_anti_right _ (Set.image_mono hF)) h

end DualReachableAvoiding

/-- The two sides of an edge that does not belong to `F` are joined by a path avoiding `F`. -/
theorem dualReachableAvoiding_of_edgeOf_notMem {d : D} (hd : M.edgeOf d ∉ F) :
    M.DualReachableAvoiding F (M.faceOf d) (M.faceOf (M.α d)) := by
  refine Graph.IsLink.reachable (e := M.dualEdgeEquiv (M.edgeOf d)) ?_
  rw [Graph.deleteEdges_isLink, M.dualEdgeEquiv.injective.mem_set_image]
  exact ⟨by simpa using M.dual.isLink_edgeOf d, hd⟩

/-- Two faces are joined by a path avoiding `F` iff they are joined by a sequence of faces in which
consecutive faces are the two sides of an edge that does not belong to `F`. -/
theorem dualReachableAvoiding_iff_reflTransGen :
    M.DualReachableAvoiding F f g ↔ Relation.ReflTransGen
      (fun f g ↦ ∃ d, M.edgeOf d ∉ F ∧ M.faceOf d = f ∧ M.faceOf (M.α d) = g) f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · suffices H : ∀ x y, (M.dual.multigraph.deleteEdges (M.dualEdgeEquiv '' F)).Walk x y →
        Relation.ReflTransGen
          (fun f g ↦ ∃ d, M.edgeOf d ∉ F ∧ M.faceOf d = f ∧ M.faceOf (M.α d) = g)
          (M.dualFaceEquiv.symm x) (M.dualFaceEquiv.symm y) by
      simpa using (dualReachableAvoiding_iff_reachable.1 h).elim (H _ _)
    intro x y p
    induction p with
    | nil => exact .refl
    | cons e he _ ih =>
      rw [Graph.deleteEdges_isLink, multigraph_isLink_iff] at he
      obtain ⟨⟨d, rfl, rfl, rfl⟩, hd⟩ := he
      rw [← dualEdgeEquiv_edgeOf, M.dualEdgeEquiv.injective.mem_set_image] at hd
      exact .head ⟨d, hd, by simp, by simp⟩ ih
  · induction h with
    | refl => exact .refl _ _
    | tail _ hstep ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := hstep
      exact ih.trans (dualReachableAvoiding_of_edgeOf_notMem hd)

/-- A function on the faces that takes the same value on the two sides of every edge not in `F` is
constant along the paths of faces avoiding `F`. -/
theorem DualReachableAvoiding.apply_eq {β : Type*} {h : M.Face → β}
    (hfg : M.DualReachableAvoiding F f g)
    (hh : ∀ d, M.edgeOf d ∉ F → h (M.faceOf (M.α d)) = h (M.faceOf d)) : h f = h g := by
  rw [dualReachableAvoiding_iff_reflTransGen] at hfg
  induction hfg with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hstep
    rw [ih, hh d hd]

end DualReachableAvoiding

/-- **The triple of the dual.** Through a numbering of the darts, the triple of the dual is the
mirror of the triple of the map with the branch points `0` and `∞` exchanged. The mirror appears
because the rotation of the dual is `φ = σ α`, while the third component of the triple is conjugate
to `φ⁻¹`. -/
theorem toPermutationTriple_dual {n : ℕ} (e : D ≃ Fin n) :
    M.dual.toPermutationTriple e = (M.toPermutationTriple e).swap0Inf.mirror := by
  apply PermutationTriple.ext_of_two <;> ext i <;> simp [toPermutationTriple_σinf]

end CombinatorialMap

end TauCeti
