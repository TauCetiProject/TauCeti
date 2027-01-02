/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
public import TauCeti.Combinatorics.PermutationTriple.Mirror

/-!
# The mirror image of a combinatorial map

The *mirror image* of a combinatorial map `M` has the darts and the edge involution `α` of `M`,
and its rotation is `σ⁻¹`: it is the map drawn on the same surface with the opposite orientation.
It has the same vertices and edges as `M`, hence the same graph and the same distances.

Its face permutation is `σ⁻¹ α = α φ⁻¹ α`. So `α` carries the faces of the mirror image to the
faces of `M`, with the cyclic order reversed: the face of `d` in the mirror image corresponds to
the face of `α d` in `M`, not to the face of `d`. To keep the face of the root, a rooted map with
root `ρ` has to be mirrored with the root `α ρ`.

## Main definitions

* `TauCeti.CombinatorialMap.mirror`: the mirror image.
* `TauCeti.CombinatorialMap.mirrorVertexEquiv`, `TauCeti.CombinatorialMap.mirrorEdgeEquiv`,
  `TauCeti.CombinatorialMap.mirrorFaceEquiv`: the bijections from the cells of a map to those of
  its mirror image.
* `TauCeti.CombinatorialMap.mirrorGraphIso`: the graph of a map is isomorphic to that of its
  mirror image.

## Main statements

* `TauCeti.CombinatorialMap.mirror_mirror`: the mirror image of the mirror image is the map itself.
* `TauCeti.CombinatorialMap.mirror_transport`: taking the mirror image commutes with relabelling the
  darts.
* `TauCeti.CombinatorialMap.facePerm_mirror`, `TauCeti.CombinatorialMap.faceDegree_mirror`: the
  face permutation of the mirror image is `α φ⁻¹ α`, and the face of `d` in the mirror image has
  the degree of the face of `α d`.
* `TauCeti.CombinatorialMap.vertexOf_mirror_facePerm_zpow`: the face of `α d` in the mirror image
  visits the vertices of the face of `d` in the reverse order.
* `TauCeti.CombinatorialMap.isConnected_mirror_iff`,
  `TauCeti.CombinatorialMap.card_connectedComponent_mirror`,
  `TauCeti.CombinatorialMap.eulerChar_mirror`, `TauCeti.CombinatorialMap.genus_mirror`,
  `TauCeti.CombinatorialMap.totalGenus_mirror` and
  `TauCeti.CombinatorialMap.isPlanar_mirror_iff` show that reflection preserves connectedness,
  the component count and, for finite maps, the Euler characteristic, genus, total genus
  and planarity.
* `TauCeti.CombinatorialMap.simple_multigraph_mirror_iff`: the mirror image has no loops and no
  multiple edges iff the map has none.
* `TauCeti.CombinatorialMap.dist_graph_mirror`: the mirror image preserves the graph distance.
* `TauCeti.CombinatorialMap.toPermutationTriple_mirror`: the triple of the mirror image is the
  mirror of the triple, relabelled by `α`.
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-- The *mirror image* of a map: the same darts and edge involution, with the inverse rotation. -/
def mirror : CombinatorialMap D where
  σ := M.σ⁻¹
  α := M.α
  α_involutive := M.α_involutive
  α_free := M.α_free

/-- The rotation of the mirror image is the inverse of the rotation. -/
@[simp]
theorem mirror_σ : M.mirror.σ = M.σ⁻¹ := (rfl)

/-- The edge involution of the mirror image is that of the map. -/
@[simp]
theorem mirror_α : M.mirror.α = M.α := (rfl)

/-- The mirror image of the mirror image is the map itself. -/
@[simp]
theorem mirror_mirror : M.mirror.mirror = M :=
  CombinatorialMap.ext (by simp) (by simp)

/-- Taking the mirror image is an involution of the maps on a type of darts. -/
theorem mirror_involutive :
    Function.Involutive (mirror : CombinatorialMap D → CombinatorialMap D) :=
  mirror_mirror

/-- Two maps with the same mirror image are equal. -/
@[simp]
theorem mirror_inj {M M' : CombinatorialMap D} : M.mirror = M'.mirror ↔ M = M' :=
  mirror_involutive.injective.eq_iff

/-- The mirror image of a relabelled map is the relabelling of the mirror image. -/
@[simp]
theorem mirror_transport {D' : Type*} (e : D ≃ D') :
    (M.transport e).mirror = M.mirror.transport e := by
  ext <;> simp

/-! ### The face permutation -/

/-- The face permutation of the mirror image is `α φ⁻¹ α`: it runs along the faces of the map
backwards, read on the opposite darts. -/
theorem facePerm_mirror : M.mirror.facePerm = M.α * M.facePerm⁻¹ * M.α := by
  ext d
  simp [facePerm_def]

/-- The powers of the face permutation of the mirror image at the opposite dart of `d` are the
opposite darts of the inverse powers of the face permutation at `d`. -/
theorem facePerm_mirror_zpow_α (i : ℤ) (d : D) :
    (M.mirror.facePerm ^ i) (M.α d) = M.α ((M.facePerm ^ (-i)) d) := by
  have h : Function.Semiconj M.α ⇑M.facePerm⁻¹ M.mirror.facePerm := fun x ↦ by
    simp [facePerm_mirror]
  rw [← h.perm_zpow_right i d, inv_zpow']

/-! ### Cells -/

/-- Two darts start at the same vertex of the mirror image iff they start at the same vertex of
the map. -/
@[simp]
theorem vertexOf_mirror_eq_iff {d d' : D} :
    M.mirror.vertexOf d = M.mirror.vertexOf d' ↔ M.vertexOf d = M.vertexOf d' := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff, mirror_σ, Equiv.Perm.sameCycle_inv]

/-- Two darts give the same edge of the mirror image iff they give the same edge of the map. -/
@[simp]
theorem edgeOf_mirror_eq_iff {d d' : D} :
    M.mirror.edgeOf d = M.mirror.edgeOf d' ↔ M.edgeOf d = M.edgeOf d' := by
  rw [edgeOf_eq_edgeOf_iff, edgeOf_eq_edgeOf_iff, mirror_α]

/-- Two darts lie in the same face of the mirror image iff their opposite darts lie in the same
face of the map. -/
@[simp]
theorem faceOf_mirror_eq_iff {d d' : D} :
    M.mirror.faceOf d = M.mirror.faceOf d' ↔ M.faceOf (M.α d) = M.faceOf (M.α d') := by
  have h : M.mirror.facePerm = M.α * M.facePerm⁻¹ * M.α⁻¹ := by
    rw [facePerm_mirror, α_inv]
  rw [faceOf_eq_faceOf_iff, faceOf_eq_faceOf_iff, h, Equiv.Perm.sameCycle_conj,
    Equiv.Perm.sameCycle_inv, α_inv]

/-- The vertices of a map are the vertices of its mirror image. -/
def mirrorVertexEquiv : M.Vertex ≃ M.mirror.Vertex :=
  Quotient.congr (Equiv.refl D) fun d d' ↦ by
    -- The relation of the setoid `SameCycle.setoid` is `SameCycle` by definition.
    change M.σ.SameCycle d d' ↔ M.mirror.σ.SameCycle (Equiv.refl D d) (Equiv.refl D d')
    rw [mirror_σ, Equiv.Perm.sameCycle_inv, Equiv.refl_apply, Equiv.refl_apply]

/-- The edges of a map are the edges of its mirror image. -/
def mirrorEdgeEquiv : M.Edge ≃ M.mirror.Edge :=
  Equiv.sameCycleQuotientCongr (Equiv.refl D) (by ext; simp)

/-- The faces of a map correspond to the faces of its mirror image: the face of `d` goes to the
face of the opposite dart `α d`. -/
def mirrorFaceEquiv : M.Face ≃ M.mirror.Face :=
  Quotient.congr M.α fun d d' ↦ by
    -- The relation of the setoid `SameCycle.setoid` is `SameCycle` by definition.
    change M.facePerm.SameCycle d d' ↔ M.mirror.facePerm.SameCycle (M.α d) (M.α d')
    simp only [← faceOf_eq_faceOf_iff, faceOf_mirror_eq_iff, α_α]

/-- The vertex of a dart corresponds to the vertex of the dart in the mirror image. -/
@[simp]
theorem mirrorVertexEquiv_vertexOf (d : D) :
    M.mirrorVertexEquiv (M.vertexOf d) = M.mirror.vertexOf d := by
  rw [vertexOf_def, vertexOf_def, mirrorVertexEquiv, Quotient.congr_mk, Equiv.refl_apply]

/-- The edge of a dart corresponds to the edge of the dart in the mirror image. -/
@[simp]
theorem mirrorEdgeEquiv_edgeOf (d : D) :
    M.mirrorEdgeEquiv (M.edgeOf d) = M.mirror.edgeOf d := by
  rw [edgeOf_def, edgeOf_def, mirrorEdgeEquiv, Equiv.sameCycleQuotientCongr_mk, Equiv.refl_apply]

/-- The face of a dart corresponds to the face of the opposite dart in the mirror image. -/
@[simp]
theorem mirrorFaceEquiv_faceOf (d : D) :
    M.mirrorFaceEquiv (M.faceOf d) = M.mirror.faceOf (M.α d) := by
  rw [faceOf_def, faceOf_def, mirrorFaceEquiv, Quotient.congr_mk]

/-- The vertex of a dart in the mirror image corresponds to the vertex of the dart. -/
@[simp]
theorem mirrorVertexEquiv_symm_vertexOf (d : D) :
    M.mirrorVertexEquiv.symm (M.mirror.vertexOf d) = M.vertexOf d := by
  rw [Equiv.symm_apply_eq, mirrorVertexEquiv_vertexOf]

/-- The edge of a dart in the mirror image corresponds to the edge of the dart. -/
@[simp]
theorem mirrorEdgeEquiv_symm_edgeOf (d : D) :
    M.mirrorEdgeEquiv.symm (M.mirror.edgeOf d) = M.edgeOf d := by
  rw [Equiv.symm_apply_eq, mirrorEdgeEquiv_edgeOf]

/-- The face of a dart in the mirror image corresponds to the face of the opposite dart. -/
@[simp]
theorem mirrorFaceEquiv_symm_faceOf (d : D) :
    M.mirrorFaceEquiv.symm (M.mirror.faceOf d) = M.faceOf (M.α d) := by
  rw [Equiv.symm_apply_eq, mirrorFaceEquiv_faceOf, α_α]

/-- **The boundary of a face of the mirror image.** The face of `α d` in the mirror image visits
the vertices of the face of `d` in the reverse order: its dart number `i` starts at the vertex of
`φ ^ (1 - i) d`. -/
theorem vertexOf_mirror_facePerm_zpow (i : ℤ) (d : D) :
    M.mirror.vertexOf ((M.mirror.facePerm ^ i) (M.α d)) =
      M.mirrorVertexEquiv (M.vertexOf ((M.facePerm ^ (1 - i)) d)) := by
  rw [facePerm_mirror_zpow_α, mirrorVertexEquiv_vertexOf, vertexOf_mirror_eq_iff,
    sub_eq_add_neg, zpow_one_add, Equiv.Perm.mul_apply, facePerm_apply, vertexOf_σ]

/-! ### Counts and degrees -/

/-- The mirror image has as many vertices as the map. -/
@[simp]
theorem vertexCount_mirror : M.mirror.vertexCount = M.vertexCount := by
  rw [vertexCount_def, mirror_σ, Equiv.Perm.orbitCount_inv, vertexCount_def]

/-- The mirror image has as many edges as the map. -/
@[simp]
theorem edgeCount_mirror : M.mirror.edgeCount = M.edgeCount := by
  rw [edgeCount_def, mirror_α, edgeCount_def]

/-- The mirror image has as many faces as the map. -/
@[simp]
theorem faceCount_mirror : M.mirror.faceCount = M.faceCount := by
  rw [← natCard_face, ← natCard_face, Nat.card_congr M.mirrorFaceEquiv]

/-- The degree of the vertex of a dart is the same in the mirror image. -/
@[simp]
theorem vertexDegree_mirror (d : D) : M.mirror.vertexDegree d = M.vertexDegree d := by
  rw [vertexDegree_def, vertexDegree_def, mirror_σ]
  exact Equiv.Perm.minimalPeriod_eq_of_forall_sameCycle_iff (Equiv.refl D)
    fun _ ↦ Equiv.Perm.sameCycle_inv

/-- The face of a dart `d` in the mirror image has the degree of the face of the opposite dart
`α d` in the map. -/
@[simp]
theorem faceDegree_mirror (d : D) : M.mirror.faceDegree d = M.faceDegree (M.α d) := by
  rw [faceDegree_def, faceDegree_def]
  refine Equiv.Perm.minimalPeriod_eq_of_forall_sameCycle_iff M.α fun y ↦ ?_
  rw [← faceOf_eq_faceOf_iff, ← faceOf_eq_faceOf_iff, faceOf_mirror_eq_iff]

/-! ### Connectedness, Euler characteristic and planarity -/

/-- A map and its mirror image have the same cartographic group. -/
@[simp]
theorem cartographicGroup_mirror : M.mirror.cartographicGroup = M.cartographicGroup := by
  have hle (N : CombinatorialMap D) : N.mirror.cartographicGroup ≤ N.cartographicGroup := by
    simp [cartographicGroup_le_iff]
  exact (hle M).antisymm (by simpa using hle M.mirror)

/-- The mirror image is connected iff the map is. -/
@[simp]
theorem isConnected_mirror_iff : M.mirror.IsConnected ↔ M.IsConnected := by
  rw [isConnected_iff, isConnected_iff, cartographicGroup_mirror]

/-- Reflection preserves the number of connected components. -/
@[simp]
theorem card_connectedComponent_mirror :
    Nat.card M.mirror.ConnectedComponent = Nat.card M.ConnectedComponent := by
  unfold ConnectedComponent
  rw [cartographicGroup_mirror]

section Finite

variable [Finite D]

/-- The mirror image has the Euler characteristic of the map. -/
@[simp]
theorem eulerChar_mirror : M.mirror.eulerChar = M.eulerChar := by
  simp only [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_mirror,
    edgeCount_mirror, faceCount_mirror]

/-- The mirror image has the genus of the map. -/
@[simp]
theorem genus_mirror : M.mirror.genus = M.genus := by
  rw [genus_eq_toNat, eulerChar_mirror, genus_eq_toNat]

/-- Reflection preserves the total genus. -/
@[simp]
theorem totalGenus_mirror : M.mirror.totalGenus = M.totalGenus := by
  simp only [totalGenus_def, card_connectedComponent_mirror, eulerChar_mirror]

/-- The mirror image is planar iff the map is. -/
@[simp]
theorem isPlanar_mirror_iff : M.mirror.IsPlanar ↔ M.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_mirror_iff, eulerChar_mirror]

end Finite

/-! ### The graph -/

/-- The mirror image has no loops and no multiple edges iff the map has none. -/
@[simp]
theorem simple_multigraph_mirror_iff : M.mirror.multigraph.Simple ↔ M.multigraph.Simple := by
  simp only [simple_multigraph_iff, mirror_α, vertexOf_mirror_eq_iff]

/-- The graph of a map is isomorphic to the graph of its mirror image, by the bijection of the
vertices that keeps the vertex of every dart. -/
noncomputable def mirrorGraphIso : M.graph ≃g M.mirror.graph where
  toEquiv := M.mirrorVertexEquiv
  map_rel_iff' {x y} := by
    simp [← Equiv.symm_apply_eq]

/-- The isomorphism of graphs is the bijection of the vertices. -/
theorem coe_mirrorGraphIso : ⇑M.mirrorGraphIso = M.mirrorVertexEquiv := (rfl)

/-- The isomorphism of graphs keeps the vertex of every dart. -/
@[simp]
theorem mirrorGraphIso_vertexOf (d : D) :
    M.mirrorGraphIso (M.vertexOf d) = M.mirror.vertexOf d := by
  rw [coe_mirrorGraphIso, mirrorVertexEquiv_vertexOf]

/-- The inverse isomorphism of graphs keeps the vertex of every dart. -/
@[simp]
theorem mirrorGraphIso_symm_vertexOf (d : D) :
    M.mirrorGraphIso.symm (M.mirror.vertexOf d) = M.vertexOf d := by
  rw [← mirrorGraphIso_vertexOf, RelIso.symm_apply_apply]

/-- The mirror image preserves the extended graph distance between the vertices of two darts. -/
@[simp]
theorem edist_graph_mirror (d d' : D) :
    M.mirror.graph.edist (M.mirror.vertexOf d) (M.mirror.vertexOf d') =
      M.graph.edist (M.vertexOf d) (M.vertexOf d') := by
  simpa using M.mirrorGraphIso.edist_eq (M.vertexOf d) (M.vertexOf d')

/-- The mirror image preserves the distances from a root dart. -/
@[simp]
theorem rootDist_mirror (ρ d : D) : M.mirror.rootDist ρ d = M.rootDist ρ d := by
  rw [rootDist_def, edist_graph_mirror, rootDist_def]

/-- **The mirror image preserves distances**: the vertices of two darts are at the same graph
distance in the mirror image and in the map. -/
@[simp]
theorem dist_graph_mirror (d d' : D) :
    M.mirror.graph.dist (M.mirror.vertexOf d) (M.mirror.vertexOf d') =
      M.graph.dist (M.vertexOf d) (M.vertexOf d') := by
  simpa using M.mirrorGraphIso.dist_eq (M.vertexOf d) (M.vertexOf d')

/-! ### The permutation triple -/

/-- **The triple of the mirror image.** Through a numbering `e` of the darts, the triple of the
mirror image is the mirror of the triple of the map, relabelled by the transport of the edge
involution `α`. The relabelling appears because the mirror of a triple conjugates `σ⁻¹` by `α`. -/
theorem toPermutationTriple_mirror {n : ℕ} (e : D ≃ Fin n) :
    M.mirror.toPermutationTriple e = e.permCongr M.α • (M.toPermutationTriple e).mirror := by
  apply PermutationTriple.ext_of_two <;> ext i <;> simp

end CombinatorialMap

end TauCeti
