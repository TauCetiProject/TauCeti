/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Component
public import TauCeti.Combinatorics.CombinatorialMap.Graph
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Relabelling the darts of a combinatorial map

A bijection `e : D ≃ D'` between two types of darts carries a combinatorial map `M` on `D` to the
map `M.transport e` on `D'`, whose rotation and edge involution are those of `M` read through `e`.
The two maps have the same cells: `e` induces bijections between their vertices, edges and faces,
and the degrees, the graph distances and connectedness agree. If the types of darts are finite,
then the Euler characteristic, the genus and planarity also agree.

For `D' = D` this is an action of `Equiv.Perm D` on the maps on `D`: `τ • M` has rotation
`τ σ τ⁻¹` and edge involution `τ α τ⁻¹`. The lemma `TauCeti.CombinatorialMap.smul_eq_transport`
rewrites `τ • M` as `M.transport τ`, so that `simp` applies the statements on the invariants of
`M.transport τ` to the action. Through a numbering `e : D ≃ Fin n` of the darts, the action is that
of `Equiv.Perm (Fin n)` on permutation triples, and a relabelling fixes `M` iff its transport is an
automorphism of the triple of `M`.

A relabelling that fixes `M` commutes with the cartographic group of `M`. If `M` is connected and
the relabelling also fixes a dart, then it is the identity: **a rooted connected map has no
symmetry**. The type of darts can be infinite in this statement.

## Main definitions

* `TauCeti.CombinatorialMap.transport`: the map on `D'` obtained from a map on `D` through a
  bijection `D ≃ D'`.
* `TauCeti.CombinatorialMap.transportEquiv`: transport along a bijection is an equivalence between
  the maps on the two types of darts.
* `TauCeti.CombinatorialMap.transportVertexEquiv`,
  `TauCeti.CombinatorialMap.transportEdgeEquiv`,
  `TauCeti.CombinatorialMap.transportFaceEquiv`: the bijections between the cells of `M` and those
  of `M.transport e`.
* `TauCeti.CombinatorialMap.transportGraphIso`: the graph of `M` is isomorphic to that of
  `M.transport e`.
* The action of `Equiv.Perm D` on `TauCeti.CombinatorialMap D` by relabelling.

## Main statements

* `TauCeti.CombinatorialMap.natCard_vertexDegree_transport` and
  `TauCeti.CombinatorialMap.natCard_vertexDegree_smul` show that relabelling preserves the number
  of vertices of each degree.
* `TauCeti.CombinatorialMap.natCard_faceDegree_transport` and
  `TauCeti.CombinatorialMap.natCard_faceDegree_smul` show that relabelling preserves the number
  of faces of each degree.
* `TauCeti.CombinatorialMap.transport_eq_iff`: the transport of `M` along `e` is `N` iff `e` is an
  isomorphism from `M` to `N`.
* `TauCeti.CombinatorialMap.componentOf_transport_eq_iff`: two darts lie in the same component of
  the transported map iff their preimages do so in the map.
* `TauCeti.CombinatorialMap.isConnected_transport_iff`,
  `TauCeti.CombinatorialMap.card_connectedComponent_transport`,
  `TauCeti.CombinatorialMap.eulerChar_transport`, `TauCeti.CombinatorialMap.genus_transport`,
  `TauCeti.CombinatorialMap.totalGenus_transport` and
  `TauCeti.CombinatorialMap.isPlanar_transport_iff` show that transport preserves connectedness,
  the component count and, for finite maps, the Euler characteristic, genus, total genus
  and planarity.
* `TauCeti.CombinatorialMap.simple_multigraph_transport_iff`: the transported map has no loops and
  no multiple edges iff the map has none.
* `TauCeti.CombinatorialMap.ballDarts_transport`: transport preserves the ball darts.
* `TauCeti.CombinatorialMap.dist_graph_transport`, `TauCeti.CombinatorialMap.dist_graph_smul`:
  transport and relabelling preserve the graph distance.
* `TauCeti.CombinatorialMap.transport_smul`: the transport along `e` of `τ • M` is the transport of
  `M`, relabelled by `e.permCongr τ`.
* `TauCeti.CombinatorialMap.toPermutationTriple_smul`: relabelling a map relabels its triple.
* `TauCeti.CombinatorialMap.permCongr_mem_automorphismGroup_iff`: the relabellings fixing a map
  are the automorphisms of its triple.
* `TauCeti.CombinatorialMap.IsConnected.eq_one_of_smul_eq_of_apply_eq`: a relabelling that fixes a
  connected map and one of its darts is the identity.

## References

* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in: Probability
  and Statistical Physics in Two and More Dimensions, Clay Math. Proc. 15 (2012), 155-211,
  Proposition 5.1 (rooted maps have no symmetry).
-/

open Equiv Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' D'' : Type*} (M : CombinatorialMap D) (e : D ≃ D')

/-! ### Transport along a bijection of the darts -/

/-- The map on `D'` obtained from a map on `D` by renaming its darts through a bijection
`e : D ≃ D'`: its rotation and its edge involution are those of `M`, read through `e`. -/
def transport : CombinatorialMap D' where
  σ := e.permCongr M.σ
  α := e.permCongr M.α
  α_involutive d := by simp
  α_free d h := M.α_free (e.symm d) (by simpa [← e.eq_symm_apply] using h)

/-- The rotation of the transported map is the transported rotation. -/
@[simp]
theorem transport_σ : (M.transport e).σ = e.permCongr M.σ := (rfl)

/-- The edge involution of the transported map is the transported edge involution. -/
@[simp]
theorem transport_α : (M.transport e).α = e.permCongr M.α := (rfl)

/-- The face permutation of the transported map is the transported face permutation. -/
@[simp]
theorem facePerm_transport : (M.transport e).facePerm = e.permCongr M.facePerm := by
  simp [facePerm_def, permCongr_mul]

/-- Transport along the identity does nothing. -/
@[simp]
theorem transport_refl : M.transport (Equiv.refl D) = M := by
  ext <;> simp

/-- Transport along `e` and then along `f` is transport along `e.trans f`. -/
@[simp]
theorem transport_transport (f : D' ≃ D'') :
    (M.transport e).transport f = M.transport (e.trans f) := by
  ext <;> simp

variable {M e} in
/-- The transport of `M` along `e` is `N` iff `e` carries the rotation and the edge involution of
`M` to those of `N`, that is, iff `e` is an isomorphism from `M` to `N`. -/
theorem transport_eq_iff {N : CombinatorialMap D'} :
    M.transport e = N ↔ ∀ d, e (M.σ d) = N.σ (e d) ∧ e (M.α d) = N.α (e d) := by
  simp only [CombinatorialMap.ext_iff, transport_σ, transport_α, permCongr_eq_iff_semiconj,
    Function.Semiconj, forall_and]

/-- Two maps with the same transport along `e` are equal. -/
@[simp]
theorem transport_inj {M M' : CombinatorialMap D} : M.transport e = M'.transport e ↔ M = M' :=
  ⟨fun h ↦ by simpa using congrArg (·.transport e.symm) h, fun h ↦ h ▸ rfl⟩

/-- Transport along a bijection `e : D ≃ D'` is an equivalence between the maps on `D` and the
maps on `D'`. -/
def transportEquiv : CombinatorialMap D ≃ CombinatorialMap D' where
  toFun M := M.transport e
  invFun M := M.transport e.symm
  left_inv M := by simp
  right_inv M := by simp

/-- The equivalence `transportEquiv` sends a map to its transport along `e`. -/
@[simp]
theorem transportEquiv_apply : transportEquiv e M = M.transport e := (rfl)

/-- The inverse of `transportEquiv` sends a map to its transport along `e.symm`. -/
@[simp]
theorem transportEquiv_symm_apply (M : CombinatorialMap D') :
    (transportEquiv e).symm M = M.transport e.symm := (rfl)

/-! ### The cells of the transported map -/

/-- Two darts start at the same vertex of the transported map iff their preimages start at the
same vertex. -/
@[simp]
theorem vertexOf_transport_eq_iff {d d' : D'} :
    (M.transport e).vertexOf d = (M.transport e).vertexOf d' ↔
      M.vertexOf (e.symm d) = M.vertexOf (e.symm d') := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff, transport_σ,
    Perm.sameCycle_permCongr_iff]

/-- Two darts lie in the same edge of the transported map iff their preimages lie in the same
edge. -/
@[simp]
theorem edgeOf_transport_eq_iff {d d' : D'} :
    (M.transport e).edgeOf d = (M.transport e).edgeOf d' ↔
      M.edgeOf (e.symm d) = M.edgeOf (e.symm d') := by
  simp [edgeOf_eq_edgeOf_iff, ← e.symm_apply_eq]

/-- Two darts lie in the same face of the transported map iff their preimages lie in the same
face. -/
@[simp]
theorem faceOf_transport_eq_iff {d d' : D'} :
    (M.transport e).faceOf d = (M.transport e).faceOf d' ↔
      M.faceOf (e.symm d) = M.faceOf (e.symm d') := by
  rw [faceOf_eq_faceOf_iff, faceOf_eq_faceOf_iff, facePerm_transport,
    Perm.sameCycle_permCongr_iff]

/-- The bijection between the vertices of a map and those of its transport along `e`, which sends
the vertex of `d` to the vertex of `e d`. -/
def transportVertexEquiv : M.Vertex ≃ (M.transport e).Vertex :=
  e.sameCycleQuotientCongr (M.transport_σ e)

/-- The bijection between the edges of a map and those of its transport along `e`, which sends the
edge of `d` to the edge of `e d`. -/
def transportEdgeEquiv : M.Edge ≃ (M.transport e).Edge :=
  e.sameCycleQuotientCongr (M.transport_α e)

/-- The bijection between the faces of a map and those of its transport along `e`, which sends the
face of `d` to the face of `e d`. -/
def transportFaceEquiv : M.Face ≃ (M.transport e).Face :=
  e.sameCycleQuotientCongr (M.facePerm_transport e)

/-- The vertex of `d` is sent to the vertex of `e d`. -/
@[simp]
theorem transportVertexEquiv_vertexOf (d : D) :
    M.transportVertexEquiv e (M.vertexOf d) = (M.transport e).vertexOf (e d) := by
  rw [vertexOf_def, vertexOf_def, transportVertexEquiv, sameCycleQuotientCongr_mk]

/-- The edge of `d` is sent to the edge of `e d`. -/
@[simp]
theorem transportEdgeEquiv_edgeOf (d : D) :
    M.transportEdgeEquiv e (M.edgeOf d) = (M.transport e).edgeOf (e d) := by
  rw [edgeOf_def, edgeOf_def, transportEdgeEquiv, sameCycleQuotientCongr_mk]

/-- The face of `d` is sent to the face of `e d`. -/
@[simp]
theorem transportFaceEquiv_faceOf (d : D) :
    M.transportFaceEquiv e (M.faceOf d) = (M.transport e).faceOf (e d) := by
  rw [faceOf_def, faceOf_def, transportFaceEquiv, sameCycleQuotientCongr_mk]

/-- The vertex of `d` in the transported map comes from the vertex of `e.symm d`. -/
@[simp]
theorem transportVertexEquiv_symm_vertexOf (d : D') :
    (M.transportVertexEquiv e).symm ((M.transport e).vertexOf d) = M.vertexOf (e.symm d) := by
  simp [symm_apply_eq]

/-- The edge of `d` in the transported map comes from the edge of `e.symm d`. -/
@[simp]
theorem transportEdgeEquiv_symm_edgeOf (d : D') :
    (M.transportEdgeEquiv e).symm ((M.transport e).edgeOf d) = M.edgeOf (e.symm d) := by
  simp [symm_apply_eq]

/-- The face of `d` in the transported map comes from the face of `e.symm d`. -/
@[simp]
theorem transportFaceEquiv_symm_faceOf (d : D') :
    (M.transportFaceEquiv e).symm ((M.transport e).faceOf d) = M.faceOf (e.symm d) := by
  simp [symm_apply_eq]

/-- Transport preserves the number of vertices. -/
@[simp]
theorem vertexCount_transport : (M.transport e).vertexCount = M.vertexCount := by
  simp [vertexCount_def, orbitCount_permCongr]

/-- Transport preserves the number of edges. -/
@[simp]
theorem edgeCount_transport : (M.transport e).edgeCount = M.edgeCount := by
  simp [edgeCount_def, orbitCount_permCongr]

/-- Transport preserves the number of faces. -/
@[simp]
theorem faceCount_transport : (M.transport e).faceCount = M.faceCount := by
  simp [faceCount_def, orbitCount_permCongr]

/-- The vertex degree of a dart of the transported map is that of its preimage. -/
@[simp]
theorem vertexDegree_transport (d : D') :
    (M.transport e).vertexDegree d = M.vertexDegree (e.symm d) := by
  rw [vertexDegree_def, vertexDegree_def, transport_σ]
  exact Perm.minimalPeriod_eq_of_forall_sameCycle_iff e.symm fun _ ↦
    Perm.sameCycle_permCongr_iff _ e

/-- The face degree of a dart of the transported map is that of its preimage. -/
@[simp]
theorem faceDegree_transport (d : D') :
    (M.transport e).faceDegree d = M.faceDegree (e.symm d) := by
  rw [faceDegree_def, faceDegree_def, facePerm_transport]
  exact Perm.minimalPeriod_eq_of_forall_sameCycle_iff e.symm fun _ ↦
    Perm.sameCycle_permCongr_iff _ e

/-- Relabelling preserves the number of vertices of each degree. -/
@[simp↓]
theorem natCard_vertexDegree_transport (j : ℕ) :
    Nat.card {v : (M.transport e).Vertex // (M.transport e).vertexDegree v.out = j} =
      Nat.card {v : M.Vertex // M.vertexDegree v.out = j} := by
  symm
  apply Nat.card_congr
  refine (M.transportVertexEquiv e).subtypeEquiv fun v ↦ ?_
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  simp only [transportVertexEquiv_vertexOf, vertexDegree_out_vertexOf, vertexDegree_transport,
    Equiv.symm_apply_apply]

/-- Relabelling preserves the number of faces of each degree. -/
@[simp↓]
theorem natCard_faceDegree_transport (j : ℕ) :
    Nat.card {f : (M.transport e).Face // (M.transport e).faceDegree f.out = j} =
      Nat.card {f : M.Face // M.faceDegree f.out = j} := by
  symm
  apply Nat.card_congr
  refine (M.transportFaceEquiv e).subtypeEquiv fun f ↦ ?_
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  simp only [transportFaceEquiv_faceOf, faceDegree_out_faceOf, faceDegree_transport,
    Equiv.symm_apply_apply]

/-! ### The global invariants of the transported map -/

/-- The cartographic group of the transported map is the transported cartographic group. -/
@[simp]
theorem cartographicGroup_transport :
    (M.transport e).cartographicGroup = M.cartographicGroup.map e.permCongrHom.toMonoidHom := by
  simp [← closure_pair_eq_cartographicGroup, MonoidHom.map_closure, permCongrHom_coe]

/-- Transport preserves connectedness. -/
@[simp]
theorem isConnected_transport_iff : (M.transport e).IsConnected ↔ M.IsConnected := by
  rw [isConnected_iff, isConnected_iff, cartographicGroup_transport,
    isPretransitive_map_permCongrHom_iff, e.nonempty_congr]

/-- Two darts lie in the same component of the transported map iff their preimages lie in the same
component of the map. -/
@[simp]
theorem componentOf_transport_eq_iff {d d' : D'} :
    (M.transport e).componentOf d = (M.transport e).componentOf d' ↔
      M.componentOf (e.symm d) = M.componentOf (e.symm d') := by
  simp only [componentOf_eq_componentOf_iff, cartographicGroup_transport, MulAction.mem_orbit_iff,
    Subtype.exists, Subgroup.mk_smul, Perm.smul_def, Subgroup.mem_map, exists_prop]
  simp [permCongrHom_coe, ← e.eq_symm_apply]

/-- The triple of the transported map for a numbering `f` of the new darts is the triple of the
map for the numbering `e.trans f`. -/
@[simp]
theorem toPermutationTriple_transport {n : ℕ} (f : D' ≃ Fin n) :
    (M.transport e).toPermutationTriple f = M.toPermutationTriple (e.trans f) :=
  PermutationTriple.ext_of_two (by ext; simp) (by ext; simp)

/-- Transport preserves the number of connected components. -/
@[simp]
theorem card_connectedComponent_transport :
    Nat.card (M.transport e).ConnectedComponent = Nat.card M.ConnectedComponent := by
  unfold ConnectedComponent
  rw [cartographicGroup_transport]
  exact e.card_orbitRelQuotient_map_permCongrHom M.cartographicGroup

section Finite

variable [Finite D] [Finite D']

/-- Transport preserves the Euler characteristic. -/
@[simp]
theorem eulerChar_transport : (M.transport e).eulerChar = M.eulerChar := by
  simp [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]

/-- Transport preserves the genus. -/
@[simp]
theorem genus_transport : (M.transport e).genus = M.genus := by
  simp [genus_eq_toNat]

/-- Transport preserves the total genus. -/
@[simp]
theorem totalGenus_transport : (M.transport e).totalGenus = M.totalGenus := by
  simp only [totalGenus_def, card_connectedComponent_transport, eulerChar_transport]

/-- Transport preserves planarity. -/
@[simp]
theorem isPlanar_transport_iff : (M.transport e).IsPlanar ↔ M.IsPlanar := by
  simp [isPlanar_iff]

end Finite

/-! ### The graph of the transported map -/

/-- The transported map has no loops and no multiple edges iff the map has none. -/
@[simp]
theorem simple_multigraph_transport_iff :
    (M.transport e).multigraph.Simple ↔ M.multigraph.Simple := by
  simp only [simple_multigraph_iff, e.symm.forall_congr_left, vertexOf_transport_eq_iff]
  simp

/-- The graph of a map is isomorphic to the graph of its transport along `e`, by the bijection of
the vertices that sends the vertex of `d` to the vertex of `e d`. -/
def transportGraphIso : M.graph ≃g (M.transport e).graph where
  toEquiv := M.transportVertexEquiv e
  map_rel_iff' {x y} := by
    simp [← Equiv.symm_apply_eq, e.exists_congr_left]

/-- The isomorphism of graphs is the bijection of the vertices. -/
theorem coe_transportGraphIso : ⇑(M.transportGraphIso e) = M.transportVertexEquiv e := (rfl)

/-- The isomorphism of graphs sends the vertex of `d` to the vertex of `e d`. -/
@[simp]
theorem transportGraphIso_vertexOf (d : D) :
    M.transportGraphIso e (M.vertexOf d) = (M.transport e).vertexOf (e d) := by
  rw [coe_transportGraphIso, transportVertexEquiv_vertexOf]

/-- The inverse isomorphism of graphs sends the vertex of `d` to the vertex of `e.symm d`. -/
@[simp]
theorem transportGraphIso_symm_vertexOf (d : D') :
    (M.transportGraphIso e).symm ((M.transport e).vertexOf d) = M.vertexOf (e.symm d) := by
  rw [RelIso.symm_apply_eq, transportGraphIso_vertexOf, e.apply_symm_apply]

/-- Transport preserves the extended graph distance: that between the vertices of two darts of the
transported map is that between the vertices of their preimages. -/
@[simp]
theorem edist_graph_transport (d d' : D') :
    (M.transport e).graph.edist ((M.transport e).vertexOf d) ((M.transport e).vertexOf d') =
      M.graph.edist (M.vertexOf (e.symm d)) (M.vertexOf (e.symm d')) := by
  simpa using (M.transportGraphIso e).edist_eq (M.vertexOf (e.symm d)) (M.vertexOf (e.symm d'))

/-- Transport preserves the distances from a root dart: the distance from `ρ` to `d` in the
transported map is that between their preimages. -/
@[simp]
theorem rootDist_transport (ρ d : D') :
    (M.transport e).rootDist ρ d = M.rootDist (e.symm ρ) (e.symm d) := by
  rw [rootDist_def, edist_graph_transport, rootDist_def]

/-- **Transport preserves distances**: the graph distance between the vertices of two darts of the
transported map is that between the vertices of their preimages. -/
@[simp]
theorem dist_graph_transport (d d' : D') :
    (M.transport e).graph.dist ((M.transport e).vertexOf d) ((M.transport e).vertexOf d') =
      M.graph.dist (M.vertexOf (e.symm d)) (M.vertexOf (e.symm d')) := by
  simpa using (M.transportGraphIso e).dist_eq (M.vertexOf (e.symm d)) (M.vertexOf (e.symm d'))

/-- Transport preserves balls: the ball darts of the transported map around `d` are the darts whose
preimages are ball darts around the preimage of `d`. -/
@[simp]
theorem ballDarts_transport (d : D') (r : ℕ) :
    (M.transport e).ballDarts d r = e.symm ⁻¹' M.ballDarts (e.symm d) r := by
  ext d'
  simp

/-! ### The action of the permutations of the darts -/

/-- The permutations of the darts act on the maps on `D` by relabelling: `τ • M` is the transport
of `M` along `τ`. -/
instance : MulAction (Perm D) (CombinatorialMap D) where
  smul τ M := M.transport τ
  one_smul M := M.transport_refl
  mul_smul τ τ' M := (M.transport_transport τ' τ).symm

variable (τ : Perm D)

/-- Relabelling by `τ` is transport along `τ`. This is the `simp` normal form, so that the lemmas
on the invariants of `M.transport τ` apply to `τ • M`. -/
@[simp]
theorem smul_eq_transport : τ • M = M.transport τ := (rfl)

/-- The transport along `e` of `τ • M` is the transport of `M`, relabelled by `e.permCongr τ`. -/
theorem transport_smul :
    (τ • M).transport e = e.permCongr τ • M.transport e := by
  ext <;> simp

/-- Transport along the identity permutation does nothing. -/
@[simp]
theorem transport_one : M.transport (1 : Perm D) = M := by
  rw [← smul_eq_transport, one_smul]

/-- Transport along a permutation and then along its inverse does nothing. -/
@[simp]
theorem transport_trans_inv : M.transport (τ.trans τ⁻¹) = M := by
  rw [Perm.inv_def, self_trans_symm, transport_refl]

/-- Transport along the inverse of a permutation and then along the permutation does nothing. -/
@[simp]
theorem transport_inv_trans : M.transport (Equiv.trans τ⁻¹ τ) = M := by
  rw [Perm.inv_def, symm_trans_self, transport_refl]

variable {M} in
/-- Relabelling a planar map gives a planar map. -/
theorem IsPlanar.smul [Finite D] (hM : M.IsPlanar) : (τ • M).IsPlanar := by
  simpa using hM

/-- Relabelling by `τ` conjugates the rotation by `τ`. -/
theorem smul_σ : (τ • M).σ = τ * M.σ * τ⁻¹ := by
  simp [permCongr_eq_mul]

/-- Relabelling by `τ` conjugates the edge involution by `τ`. -/
theorem smul_α : (τ • M).α = τ * M.α * τ⁻¹ := by
  simp [permCongr_eq_mul]

-- The type of a cell depends on the map, so `simp` cannot rewrite `τ • M` with `smul_eq_transport`
-- in an equality of cells, a count of vertices or faces by degree, or a distance between vertices.
-- The following lemmas are stated for `τ • M` for this reason.
/-- Two darts start at the same vertex of `τ • M` iff their preimages under `τ` do so in
`M`. -/
@[simp]
theorem vertexOf_smul_eq_iff {d d' : D} :
    (τ • M).vertexOf d = (τ • M).vertexOf d' ↔ M.vertexOf (τ.symm d) = M.vertexOf (τ.symm d') :=
  M.vertexOf_transport_eq_iff τ

/-- Two darts lie in the same edge of `τ • M` iff their preimages under `τ` do so in
`M`. -/
@[simp]
theorem edgeOf_smul_eq_iff {d d' : D} :
    (τ • M).edgeOf d = (τ • M).edgeOf d' ↔ M.edgeOf (τ.symm d) = M.edgeOf (τ.symm d') :=
  M.edgeOf_transport_eq_iff τ

/-- Two darts lie in the same face of `τ • M` iff their preimages under `τ` do so in
`M`. -/
@[simp]
theorem faceOf_smul_eq_iff {d d' : D} :
    (τ • M).faceOf d = (τ • M).faceOf d' ↔ M.faceOf (τ.symm d) = M.faceOf (τ.symm d') :=
  M.faceOf_transport_eq_iff τ

/-- Permuting the darts preserves the number of vertices of each degree. -/
@[simp↓]
theorem natCard_vertexDegree_smul (j : ℕ) :
    Nat.card {v : (τ • M).Vertex // (τ • M).vertexDegree v.out = j} =
      Nat.card {v : M.Vertex // M.vertexDegree v.out = j} :=
  M.natCard_vertexDegree_transport τ j

/-- Permuting the darts preserves the number of faces of each degree. -/
@[simp↓]
theorem natCard_faceDegree_smul (j : ℕ) :
    Nat.card {f : (τ • M).Face // (τ • M).faceDegree f.out = j} =
      Nat.card {f : M.Face // M.faceDegree f.out = j} :=
  M.natCard_faceDegree_transport τ j

/-- Relabelling preserves the extended graph distance: that between the vertices of two darts of
`τ • M` is that between the vertices of their preimages under `τ` in `M`. -/
@[simp]
theorem edist_graph_smul (d d' : D) :
    (τ • M).graph.edist ((τ • M).vertexOf d) ((τ • M).vertexOf d') =
      M.graph.edist (M.vertexOf (τ.symm d)) (M.vertexOf (τ.symm d')) :=
  M.edist_graph_transport τ d d'

/-- **Relabelling preserves distances**: the graph distance between the vertices of two darts of
`τ • M` is that between the vertices of their preimages under `τ` in `M`. -/
@[simp]
theorem dist_graph_smul (d d' : D) :
    (τ • M).graph.dist ((τ • M).vertexOf d) ((τ • M).vertexOf d') =
      M.graph.dist (M.vertexOf (τ.symm d)) (M.vertexOf (τ.symm d')) :=
  M.dist_graph_transport τ d d'

/-- **Relabelling a map relabels its triple.** Through a numbering `e` of the darts, relabelling
by `τ` is the action of the transported permutation on permutation triples. -/
theorem toPermutationTriple_smul {n : ℕ} (e : D ≃ Fin n) :
    (τ • M).toPermutationTriple e = e.permCongr τ • M.toPermutationTriple e :=
  PermutationTriple.ext_of_two
    (by simp only [toPermutationTriple_σ0, PermutationTriple.smul_σ0, smul_σ, permCongr_mul,
      permCongr_inv])
    (by simp only [toPermutationTriple_σ1, PermutationTriple.smul_σ1, smul_α, permCongr_mul,
      permCongr_inv])

/-- The relabellings that fix a map are the permutations commuting with its cartographic group. -/
theorem stabilizer_eq_centralizer_cartographicGroup :
    MulAction.stabilizer (Perm D) M =
      Subgroup.centralizer (M.cartographicGroup : Set (Perm D)) := by
  ext τ
  have h : τ • M = M ↔ τ * M.σ = M.σ * τ ∧ τ * M.α = M.α * τ := by
    rw [CombinatorialMap.ext_iff, smul_σ, smul_α, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  rw [MulAction.mem_stabilizer_iff, h, ← closure_pair_eq_cartographicGroup,
    Subgroup.centralizer_closure]
  simp [Subgroup.mem_centralizer_iff, eq_comm]

/-- **Symmetries of a map and of its triple.** Through a numbering `e` of the darts, the
relabellings that fix a map are the automorphisms of its permutation triple. -/
theorem permCongr_mem_automorphismGroup_iff {n : ℕ} (e : D ≃ Fin n) :
    e.permCongr τ ∈ (M.toPermutationTriple e).automorphismGroup ↔ τ • M = M := by
  rw [PermutationTriple.mem_automorphismGroup_iff, CombinatorialMap.ext_iff, smul_σ, smul_α]
  simp only [toPermutationTriple_σ0, toPermutationTriple_σ1, ← permCongr_inv, ← permCongr_mul,
    EmbeddingLike.apply_eq_iff_eq]

variable {M τ} in
/-- **A rooted connected map has no symmetry.** A relabelling that fixes a connected map and one
of its darts is the identity. The type of darts can be infinite. -/
theorem IsConnected.eq_one_of_smul_eq_of_apply_eq (hM : M.IsConnected) (hτ : τ • M = M) {r : D}
    (hr : τ r = r) : τ = 1 :=
  Subgroup.eq_one_of_mem_centralizer_of_apply_eq hM.isPretransitive
    (M.stabilizer_eq_centralizer_cartographicGroup ▸ MulAction.mem_stabilizer_iff.2 hτ) hr

end CombinatorialMap

end TauCeti
