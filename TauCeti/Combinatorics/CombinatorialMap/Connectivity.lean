/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import TauCeti.Combinatorics.CombinatorialMap.Dual
public import TauCeti.Combinatorics.CombinatorialMap.Graph
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Connectedness and bridges of a combinatorial map

A combinatorial map is connected when its cartographic group `⟨σ, α⟩` acts transitively on a
nonempty type of darts. This file expresses connectedness through the graph on the vertices, and
characterizes the bridges of a planar map by its faces.

Two darts lie in one orbit of the cartographic group iff their vertices are joined by a path in the
graph of the map: the rotation keeps the vertex of a dart, and the edge involution follows an edge.
Hence a map is connected iff its graph is.

An edge of a multigraph is a *bridge* when it is the only edge between some set of vertices and its
complement. If the edge of a dart `d` is a bridge and the face of `d` is finite, then the boundary
of this face crosses the edge back, so the opposite dart `α d` lies in the same face. This can fail
for an infinite face: every edge of the bi-infinite path is a bridge, but its two darts lie in
different faces. The converse holds for planar maps. It fails on the torus, where the map with one
vertex and one face has two edges and no bridge. In the dual map, the edge of `d` is a loop iff `d`
and `α d` lie in one face, so the bridges of a planar map are the loops of its dual.

## Main statements

* `TauCeti.CombinatorialMap.IsConnected.eq_or_eq_α_of_σ_eq_self`: a connected map in which the
  rotation fixes both darts of an edge has no other dart.
* `TauCeti.CombinatorialMap.reachable_vertexOf_iff`: the components of the graph correspond to the
  orbits of the cartographic group.
* `TauCeti.CombinatorialMap.isConnected_iff_graph_connected`: a map is connected iff its graph is.
* `TauCeti.CombinatorialMap.IsConnected.rootDist_eq_dist`: in a connected map, the extended
  distance from the root is the graph distance.
* `TauCeti.CombinatorialMap.isConnected_of_forall_exists_apply_α_lt`: if a map has finitely
  many vertices, with labels that decrease along some edge at each vertex other than `v`, then it is
  connected.
* `TauCeti.CombinatorialMap.faceOf_α_eq_of_isBridge`: a finite face with a bridge on its boundary
  lies on both sides of it.
* `TauCeti.CombinatorialMap.IsPlanar.isBridge_edgeOf_iff`: in a planar map, an edge is a bridge iff
  its two darts lie in the same face.
* `TauCeti.CombinatorialMap.IsPlanar.isEdgeCut_singleton_iff_dual_isLoopAt`: in a planar map, an
  edge is a bridge iff it is a loop of the dual.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, 2.1, p. 987 (a
  map is connected iff its graph is).
-/

open Equiv Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D}

/-! ### Connectedness and the graph -/

/-- If the rotation of a connected map fixes both darts of an edge, then the map is this single
edge: it has no other dart. -/
theorem IsConnected.eq_or_eq_α_of_σ_eq_self (hM : M.IsConnected) {d : D} (hd : M.σ d = d)
    (hα : M.σ (M.α d) = M.α d) (x : D) : x = d ∨ x = M.α d := by
  refine (M.isConnected_iff_forall_invariant.1 hM).2 (fun x ↦ x = d ∨ x = M.α d) (fun x ↦ ?_)
    (fun x ↦ ?_) d x (Or.inl rfl)
  · rw [M.σ.injective.eq_iff' hd, M.σ.injective.eq_iff' hα]
  · rw [M.α.injective.eq_iff' (M.α_α d), M.α.injective.eq_iff, or_comm]

variable (M) in
/-- For a group of permutations of the darts that contains the rotation, the orbit of a dart is
determined by its vertex. -/
private theorem orbit_out_vertexOf {H : Subgroup (Perm D)} (hσ : M.σ ∈ H) (x : D) :
    MulAction.orbit H (M.vertexOf x).out = MulAction.orbit H x :=
  (M.vertexOf_eq_vertexOf_iff.1 (M.vertexOf_out _)).apply_eq_of_apply_eq fun _ ↦
    ((MulAction.exists_mem_smul_eq_iff_orbit_eq (H := H)).1 ⟨M.σ, hσ, rfl⟩).symm

/-- **The components of the graph correspond to the orbits of the cartographic group**: the vertices
of two darts are joined by a path in the graph of a map iff a word in `σ` and `α` carries one dart
to the other. -/
theorem reachable_vertexOf_iff {d d' : D} :
    M.graph.Reachable (M.vertexOf d) (M.vertexOf d') ↔
      d ∈ MulAction.orbit M.cartographicGroup d' := by
  constructor
  · -- The orbit of a dart depends only on its vertex, and is the same at both ends of an edge.
    intro h
    have hout := h.apply_eq_apply (f := fun v ↦ MulAction.orbit M.cartographicGroup v.out) <| by
      intro v w hvw
      obtain ⟨-, x, rfl, rfl⟩ := M.graph_adj_iff_exists_dart.1 hvw
      simp only [M.orbit_out_vertexOf M.σ_mem_cartographicGroup]
      exact MulAction.exists_mem_smul_eq_iff_orbit_eq.1 ⟨M.α, M.α_mem_cartographicGroup, rfl⟩
    simpa only [M.orbit_out_vertexOf M.σ_mem_cartographicGroup, MulAction.orbit_eq_iff] using hout
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [← closure_pair_eq_cartographicGroup] at hg
    rw [← SimpleGraph.ConnectedComponent.eq]
    refine apply_eq_of_mem_closure (f := fun x ↦ M.graph.connectedComponentMk (M.vertexOf x))
      ?_ hg d'
    rintro g (rfl | rfl) x
    · rw [Perm.smul_def, vertexOf_σ]
    · rw [Perm.smul_def]
      exact SimpleGraph.ConnectedComponent.sound (M.reachable_vertexOf_α x).symm

variable (M) in
/-- **A map is connected iff its graph is.** Both conditions require a dart, or equivalently a
vertex. -/
theorem isConnected_iff_graph_connected : M.IsConnected ↔ M.graph.Connected := by
  have hpre : MulAction.IsPretransitive M.cartographicGroup D ↔ M.graph.Preconnected :=
    calc MulAction.IsPretransitive M.cartographicGroup D
      _ ↔ ∀ d d', d ∈ MulAction.orbit M.cartographicGroup d' :=
        (MulAction.isPretransitive_iff _ _).trans forall_comm
      _ ↔ M.graph.Preconnected := by
        simp_rw [← reachable_vertexOf_iff]
        exact M.vertexOf_surjective.forall₂.symm
  rw [isConnected_iff, SimpleGraph.connected_iff, hpre, and_comm, nonempty_quotient_iff]

/-- The graph of a connected map is connected. -/
theorem IsConnected.graph_connected (hM : M.IsConnected) : M.graph.Connected :=
  M.isConnected_iff_graph_connected.1 hM

/-- In a connected map, the extended distance from the root to a dart is the graph distance between
their vertices. -/
theorem IsConnected.rootDist_eq_dist (hM : M.IsConnected) (ρ d : D) :
    M.rootDist ρ d = M.graph.dist (M.vertexOf ρ) (M.vertexOf d) := by
  rw [rootDist_def, (hM.graph_connected.preconnected _ _).coe_dist_eq_edist]

/-- If labels on the darts of a map with finitely many vertices are constant around each vertex, and
every vertex other than `v` has a neighbour with a smaller label, then the map is connected. -/
theorem isConnected_of_forall_exists_apply_α_lt [Finite M.Vertex] {β : Type*} [Preorder β]
    {ℓ : D → β} {v : M.Vertex} (hσ : ∀ x, ℓ (M.σ x) = ℓ x)
    (hv : ∀ x, M.vertexOf x ≠ v → ∃ y, M.vertexOf y = M.vertexOf x ∧ ℓ (M.α y) < ℓ y) :
    M.IsConnected := by
  obtain ⟨c, rfl⟩ := M.comp_σ_eq_self_iff.1 (funext hσ)
  let _ : Preorder M.Vertex := Preorder.lift c
  rw [isConnected_iff_graph_connected]
  refine SimpleGraph.connected_of_exists_adj_lt v (M.vertexOf_surjective.forall.2 fun x hx ↦ ?_)
  obtain ⟨y, hyx, hy⟩ := hv x hx
  have hlt : c (M.vertexOf (M.α y)) < c (M.vertexOf x) := by simpa [hyx] using hy
  exact ⟨_, hlt, M.graph_adj_iff_exists_dart.2
    ⟨fun h ↦ hlt.ne (congrArg c h), M.α y, rfl, by rw [α_α, hyx]⟩⟩

/-! ### Bridges -/

variable (M) in
/-- **A finite face lies on both sides of a bridge on its boundary.** If the edge of `d` is a
bridge of the multigraph and the face of `d` is finite, then the opposite dart `α d` lies in the
face of `d`. The map need not be planar. The face has to be finite: the two darts of an edge of the
bi-infinite path lie in different faces. -/
theorem faceOf_α_eq_of_isBridge {d : D} (h : M.multigraph.IsBridge (M.edgeOf d))
    (hd : M.faceDegree d ≠ 0) : M.faceOf (M.α d) = M.faceOf d := by
  obtain ⟨S, -, hS, hdS, hαS⟩ :=
    h.isEdgeCut_singleton.exists_of_isLink (M.isLink_edgeOf d) (Set.mem_singleton _)
  by_contra hne
  -- The walk around the face leaves `S` at its first step and never comes back.
  have hout (k : ℕ) (hk : k < M.faceDegree d) : M.vertexOf (M.facePerm^[k + 1] d) ∉ S := by
    induction k with
    | zero => simpa using hαS
    | succ k ih =>
      have hx : M.facePerm^[k + 1] d ≠ d :=
        mt (M.iterate_facePerm_eq_self_iff hk).1 k.succ_ne_zero
      have hface : M.faceOf (M.facePerm^[k + 1] d) = M.faceOf d :=
        congrFun (iterate_invariant (funext M.faceOf_facePerm) (k + 1)) d
      have hedge : M.edgeOf (M.facePerm^[k + 1] d) ∉ M.multigraph.edgeCut S := by
        rw [hS, Set.mem_singleton_iff, eq_comm, edgeOf_eq_edgeOf_iff]
        rintro (hx' | hx')
        · exact hx hx'
        · exact hne (hx' ▸ hface)
      rw [(M.isLink_edgeOf_facePerm _).mem_edgeCut_iff] at hedge
      rw [iterate_succ_apply']
      have := ih (by omega)
      tauto
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
  refine hout k (by omega) ?_
  rwa [← Nat.succ_eq_add_one, ← hk, iterate_facePerm_faceDegree]

/-- In a planar map, if the two darts of an edge lie in one face, then no word in `σ` and in the
edge involution with this edge removed carries one of these darts to the other. -/
private theorem IsPlanar.α_notMem_orbit [Finite D] [DecidableEq D] (hM : M.IsPlanar) {d : D}
    (h : M.faceOf (M.α d) = M.faceOf d) :
    M.α d ∉ MulAction.orbit (Subgroup.closure {M.σ, M.α * swap d (M.α d)}) d := by
  set τ := M.α * swap d (M.α d) with hτ
  have hbound := M.σ.orbitCount_add_orbitCount_add_orbitCount_mul_le τ
  set K := Subgroup.closure {M.σ, τ}
  intro hmem
  have hd : d ≠ M.α d := (M.α_free d).symm
  -- Removing the edge cuts a cycle of `α` and a cycle of `φ`.
  have hE : orbitCount τ = M.edgeCount + 1 := by
    rw [M.edgeCount_def]
    exact orbitCount_mul_swap_of_sameCycle hd ⟨1, by simp⟩
  have hF : orbitCount (τ * M.σ) = M.faceCount + 1 := by
    rw [orbitCount_mul_comm, hτ, ← mul_assoc, ← facePerm_def, M.faceCount_def]
    exact orbitCount_mul_swap_of_sameCycle hd (M.faceOf_eq_faceOf_iff.1 h.symm)
  -- Since `α d` lies in the `K`-orbit of `d`, the group `K` still has a single orbit.
  have hle : M.cartographicGroup ≤ Subgroup.closure (insert (swap d (M.α d)) (K : Set _)) := by
    have hK : K ≤ Subgroup.closure (insert (swap d (M.α d)) (K : Set _)) := fun g hg ↦
      Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)
    have hα : τ * swap d (M.α d) = M.α := mul_swap_mul_self _ _ _
    have hmul := mul_mem (hK (Subgroup.subset_closure (.inr rfl)))
      (Subgroup.subset_closure (Set.mem_insert (swap d (M.α d)) _))
    rw [hα] at hmul
    exact M.cartographicGroup_le_iff.2 ⟨hK (Subgroup.subset_closure (.inl rfl)), hmul⟩
  have hcard := MulAction.card_orbitRelQuotient_anti (X := D) hle
  rw [card_orbitRelQuotient_closure_insert_swap_of_mem_orbit hmem,
    M.isConnected_iff_card_connectedComponent_eq_one.1 hM.isConnected] at hcard
  have hχ := hM.vertexCount_sub_edgeCount_add_faceCount
  rw [hE, hF, ← M.vertexCount_def, ← M.two_mul_edgeCount] at hbound
  omega

/-- **Bridges of a planar map.** An edge of a planar map is a bridge iff its two darts lie in the
same face. -/
theorem IsPlanar.isBridge_edgeOf_iff [Finite D] (hM : M.IsPlanar) {d : D} :
    M.multigraph.IsBridge (M.edgeOf d) ↔ M.faceOf (M.α d) = M.faceOf d := by
  classical
  refine ⟨fun h ↦ M.faceOf_α_eq_of_isBridge h
    (M.faceDegree_pos_iff.2 (M.facePerm.injective.mem_periodicPts d)).ne', fun h ↦ ?_⟩
  -- The cut of the set of vertices that `d` reaches without crossing its edge.
  let τ := M.α * swap d (M.α d)
  let K := Subgroup.closure {M.σ, τ}
  have hσK : M.σ ∈ K := Subgroup.subset_closure (.inl rfl)
  have hτK : τ ∈ K := Subgroup.subset_closure (.inr rfl)
  let S : Set M.Vertex := {v | MulAction.orbit K v.out = MulAction.orbit K d}
  have hS (x : D) : M.vertexOf x ∈ S ↔ MulAction.orbit K x = MulAction.orbit K d := by
    rw [Set.mem_ofPred_eq, M.orbit_out_vertexOf hσK]
  have hαd : M.vertexOf (M.α d) ∉ S := fun hmem ↦
    hM.α_notMem_orbit h (MulAction.orbit_eq_iff.1 ((hS _).1 hmem))
  have hdS : M.vertexOf d ∈ S := (hS d).2 rfl
  refine Graph.isEdgeCut_iff.2 ⟨S, Set.ext fun e ↦ ?_⟩
  obtain ⟨x, rfl⟩ := M.edgeOf_surjective e
  rw [(M.isLink_edgeOf x).mem_edgeCut_iff, Set.mem_singleton_iff, eq_comm, edgeOf_eq_edgeOf_iff]
  rcases eq_or_ne x d with rfl | hxd
  · tauto
  rcases eq_or_ne x (M.α d) with rfl | hxαd
  · rw [α_α]
    tauto
  -- The edge of `x` is not the one removed, so its two ends are on the same side.
  have hτx : τ x = M.α x := by rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxd hxαd]
  have hx : MulAction.orbit K x = MulAction.orbit K (M.α x) :=
    (MulAction.exists_mem_smul_eq_iff_orbit_eq (H := K)).1 ⟨τ, hτK, hτx⟩
  rw [hS, hS, hx]
  tauto

/-- **Bridges and dual loops.** In a planar map, a single edge is an edge cut iff the corresponding
edge of the dual is a loop. -/
theorem IsPlanar.isEdgeCut_singleton_iff_dual_isLoopAt [Finite D] (hM : M.IsPlanar) {d : D} :
    M.multigraph.IsEdgeCut {M.edgeOf d} ↔
      M.dual.multigraph.IsLoopAt (M.dual.edgeOf d) (M.dual.vertexOf d) := by
  rw [isLoopAt_edgeOf_iff, dual_α, vertexOf_dual_eq_iff, ← hM.isBridge_edgeOf_iff, Graph.IsBridge]

end CombinatorialMap

end TauCeti
