/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Blocks of simple graphs

A block is a maximal set of vertices whose induced graph is connected and has no cut vertex.
Singleton isolated vertices and the endpoints of bridge edges are therefore retained as blocks;
this convention makes blocks cover every vertex and every edge, and is the one used by the
block--cut incidence graph.

This file introduces the block predicate and its basic maximality API. It proves that every
vertex, and both ends of every edge, lie in some block. Distinct blocks meet in at most one vertex,
so the block containing the endpoints of an edge is unique.

Combining maximality of blocks with the ear lemma
`SimpleGraph.Walk.IsPath.not_isCutVertex_induce_union_support` shows that a common vertex of two
distinct blocks lies on every walk from one block to the other
(`SimpleGraph.IsBlock.mem_support_of_ne`), so it is a cut vertex.
Conversely, a cut vertex lies in two distinct blocks, giving
`SimpleGraph.isCutVertex_iff_exists_isBlock_ne`; a vertex that is not a cut vertex lies in exactly
one block. These are the incidences of the block--cut forest.

For blocks with at least three vertices, the defining condition is equivalent to maximal
2-vertex-connectivity. This identifies the large blocks with the maximal induced subgraphs that
are 2-vertex-connected, while retaining bridge blocks and isolated vertices in the general block
definition.

The definition and the cut-vertex characterization follow R. Diestel, *Graph Theory*, 5th ed.,
Graduate Texts in Mathematics 173, Springer, 2017, Section 3.1, with isolated vertices included as
singleton blocks.
-/

public section

open Set

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V} {B C : Set V} {u v : V}

/-! ### Blocks -/

/-- A block of a simple graph is a maximal vertex set inducing a connected graph with no cut
vertex. In particular, isolated vertices are singleton blocks and bridge edges give two-vertex
blocks. -/
def IsBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  Maximal (fun C : Set V ↦
    (G.induce C).Connected ∧ ∀ v, ¬(G.induce C).IsCutVertex v) B

/-- The defining characterization of a block, including its maximality among connected induced
subgraphs without cut vertices. -/
theorem isBlock_iff : G.IsBlock B ↔
    (G.induce B).Connected ∧
      (∀ v, ¬(G.induce B).IsCutVertex v) ∧
      ∀ ⦃C⦄, (G.induce C).Connected →
        (∀ v, ¬(G.induce C).IsCutVertex v) → B ⊆ C → B = C := by
  rw [IsBlock, maximal_subset_iff]
  constructor
  · rintro ⟨⟨hconn, hcut⟩, hmax⟩
    exact ⟨hconn, hcut, fun {C} hconn hcut hBC ↦ hmax ⟨hconn, hcut⟩ hBC⟩
  · rintro ⟨hconn, hcut, hmax⟩
    exact ⟨⟨hconn, hcut⟩, fun _ ⟨hconn, hcut⟩ hBC ↦ hmax hconn hcut hBC⟩

/-- The graph induced by a block is connected. -/
theorem IsBlock.connected (hB : G.IsBlock B) : (G.induce B).Connected :=
  hB.prop.1

/-- The graph induced by a block has no cut vertex. -/
theorem IsBlock.not_isCutVertex (hB : G.IsBlock B) (v : B) :
    ¬(G.induce B).IsCutVertex v :=
  hB.prop.2 v

/-- A block is nonempty. -/
theorem IsBlock.nonempty (hB : G.IsBlock B) : B.Nonempty :=
  let ⟨v⟩ := hB.connected.nonempty
  ⟨v, v.property⟩

/-- A block equals any larger vertex set that also induces a connected graph without cut
vertices. -/
theorem IsBlock.eq_of_subset (hB : G.IsBlock B) (hconn : (G.induce C).Connected)
    (hcut : ∀ v, ¬(G.induce C).IsCutVertex v) (hBC : B ⊆ C) : B = C :=
  Maximal.eq_of_subset hB ⟨hconn, hcut⟩ hBC

/-- A block containing two distinct vertices contains a neighbour of the first vertex. -/
theorem IsBlock.exists_adj_of_mem_of_ne (hB : G.IsBlock B) (huB : u ∈ B) (hvB : v ∈ B)
    (huv : u ≠ v) : ∃ w ∈ B, G.Adj u w := by
  obtain ⟨p⟩ := hB.connected.preconnected ⟨u, huB⟩ ⟨v, hvB⟩
  have hp : ¬p.Nil := Walk.not_nil_of_ne fun h ↦ huv (congrArg Subtype.val h)
  exact ⟨p.snd, p.snd.property, induce_adj.mp (p.adj_snd hp)⟩

/-- Graph isomorphisms send blocks to blocks by taking the image of their vertex sets. -/
theorem IsBlock.image {W : Type*} {H : SimpleGraph W} (hB : G.IsBlock B) (e : G ≃g H) :
    H.IsBlock (e '' B) := by
  have transport {C : Set V} {D : Set W} (i : G.induce C ≃g H.induce D) :
      ((H.induce D).Connected ∧ ∀ w, ¬(H.induce D).IsCutVertex w) ↔
        ((G.induce C).Connected ∧ ∀ v, ¬(G.induce C).IsCutVertex v) := by
    rw [← i.connected_iff, i.surjective.forall]
    simp only [i.isCutVertex_iff]
  have hBC := (transport (e.induce (e.injective.bijOn_image (s := B)))).mpr
    ⟨hB.connected, hB.not_isCutVertex⟩
  refine isBlock_iff.mpr ⟨hBC.1, hBC.2, ?_⟩
  intro C hconn hcut hsub
  obtain ⟨hc, hn⟩ := (transport
    (e.symm.induce (e.symm.injective.bijOn_image (s := C))).symm).mp ⟨hconn, hcut⟩
  have hEq := hB.eq_of_subset hc hn ((e.toEquiv.subset_symm_image B C).mpr hsub)
  exact hEq ▸ e.toEquiv.image_symm_image C

/-- A vertex set is a block if and only if its image under a graph isomorphism is. -/
@[simp]
theorem Iso.isBlock_image_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsBlock (e '' B) ↔ G.IsBlock B := by
  constructor
  · intro h
    exact e.toEquiv.symm_image_image B ▸ h.image e.symm
  · exact fun h ↦ h.image e

/-! ### Existence -/

/-- Every connected induced subgraph without cut vertices is contained in a block. -/
theorem exists_isBlock_superset (hconn : (G.induce B).Connected)
    (hcut : ∀ v, ¬(G.induce B).IsCutVertex v) :
    ∃ C, G.IsBlock C ∧ B ⊆ C := by
  let P : Set (Set V) :=
    {C | (G.induce C).Connected ∧ ∀ v, ¬(G.induce C).IsCutVertex v}
  have hBP : B ∈ P := ⟨hconn, hcut⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ C ∈ P, ∀ D ∈ c, D ⊆ C := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun D hD ↦ Set.subset_sUnion_of_mem hD⟩
    · apply G.induce_sUnion_connected_of_pairwise_not_disjoint hne
      · intro C D hC hD
        by_cases hCD : C = D
        · subst D
          obtain ⟨v, hv⟩ := (hc hC).1.nonempty
          exact ⟨v, hv, hv⟩
        · rcases hchain hC hD hCD with hCD' | hDC
          · obtain ⟨v, hv⟩ := (hc hC).1.nonempty
            exact ⟨v, hv, hCD' hv⟩
          · obtain ⟨v, hv⟩ := (hc hD).1.nonempty
            exact ⟨v, hDC hv, hv⟩
      · exact fun hC ↦ (hc hC).1
    · intro x
      exact not_isCutVertex_induce_sUnion_of_directedOn hchain.directedOn
        (fun C hC hx ↦ (hc hC).2 ⟨x, hx⟩)
  obtain ⟨C, hBC, hC⟩ := zorn_subset_nonempty P hchain B hBP
  exact ⟨C, by simpa only [IsBlock, P, Set.mem_ofPred_eq] using hC, hBC⟩

/-- Every vertex of a simple graph belongs to a block. -/
theorem exists_isBlock_mem (G : SimpleGraph V) (v : V) :
    ∃ B, G.IsBlock B ∧ v ∈ B := by
  have hconn : (G.induce {v}).Connected := by
    rw [G.induce_singleton_eq_top]
    exact Connected.of_subsingleton
  obtain ⟨B, hB, hvB⟩ := exists_isBlock_superset hconn (G.not_isCutVertex_induce_singleton v)
  exact ⟨B, hB, hvB (Set.mem_singleton v)⟩

/-- A singleton is a block exactly when its vertex is isolated. -/
@[simp]
theorem isBlock_singleton_iff_isIsolated (G : SimpleGraph V) (v : V) :
    G.IsBlock {v} ↔ G.IsIsolated v := by
  constructor
  · intro hB w hvw
    have heq : ({v} : Set V) = {v, w} :=
      hB.eq_of_subset (G.induce_pair_connected_of_adj hvw) (G.not_isCutVertex_induce_pair v w)
        (Set.singleton_subset_iff.mpr (Set.mem_insert v {w}))
    have hw : w ∈ ({v} : Set V) := by
      rw [heq]
      simp
    have hwv : w = v := Set.mem_singleton_iff.mp hw
    exact G.irrefl (hwv ▸ hvw)
  · intro hv
    rw [IsBlock, maximal_subset_iff]
    have hconn : (G.induce {v}).Connected := by
      rw [G.induce_singleton_eq_top]
      exact Connected.of_subsingleton
    refine ⟨⟨hconn, G.not_isCutVertex_induce_singleton v⟩, ?_⟩
    rintro C ⟨hconn, -⟩ hvC
    apply Set.Subset.antisymm
    · exact hvC
    · intro x hx
      have hxv : x = v := by
        by_contra hxv
        have hreach : G.Reachable x v :=
          (hconn.preconnected ⟨x, hx⟩ ⟨v, hvC (Set.mem_singleton v)⟩).map
            (Embedding.induce C).toHom
        exact (not_reachable_of_neighborSet_right_eq_empty hxv hv.neighborSet_eq_empty) hreach
      exact hxv ▸ Set.mem_singleton v

/-- A block containing a non-isolated vertex has at least two vertices. -/
theorem IsBlock.nontrivial_of_not_isIsolated (hB : G.IsBlock B) (hvB : v ∈ B)
    (hv : ¬G.IsIsolated v) : B.Nontrivial := by
  by_contra hB'
  have hBv : B = {v} := Set.not_nontrivial_iff.mp hB' |>.eq_singleton_of_mem hvB
  exact hv ((G.isBlock_singleton_iff_isIsolated v).mp (hBv ▸ hB))

/-- Every edge of a simple graph has both endpoints in some block. -/
theorem Adj.exists_isBlock_superset_pair (h : G.Adj u v) :
    ∃ B, G.IsBlock B ∧ {u, v} ⊆ B :=
  exists_isBlock_superset (G.induce_pair_connected_of_adj h) (G.not_isCutVertex_induce_pair u v)

/-- The endpoints of a bridge edge form a block. -/
theorem IsBridge.isBlock_pair (hb : G.IsBridge s(u, v)) (h : G.Adj u v) :
    G.IsBlock ({u, v} : Set V) := by
  rw [isBlock_iff]
  refine ⟨G.induce_pair_connected_of_adj h, G.not_isCutVertex_induce_pair u v, ?_⟩
  intro C hconn hcut huvC
  apply Set.Subset.antisymm huvC
  intro x hxC
  by_contra hxuv
  have hxu : x ≠ u := fun hxu ↦ hxuv (by simp [hxu])
  have hxv : x ≠ v := fun hxv ↦ hxuv (by simp [hxv])
  have hthree : ({u, v, x} : Set V) ⊆ C := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact huvC (by simp)
    · exact huvC (by simp)
    · exact hxC
  have hcard : 3 ≤ C.encard := by
    have := Set.encard_le_encard hthree
    have hencard : ({u, v, x} : Set V).encard = 3 := by
      exact Set.encard_eq_three.mpr ⟨u, v, x, h.ne, hxu.symm, hxv.symm, rfl⟩
    rwa [hencard] at this
  have hvertex : (G.induce C).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff, ENat.card_coe_set_eq]
    exact ⟨hcard, hconn, hcut⟩
  let uC : C := ⟨u, huvC (by simp)⟩
  let vC : C := ⟨v, huvC (by simp)⟩
  have hbridge : (G.induce C).IsBridge s(uC, vC) := hb.induce uC.property vC.property
  exact (isEdgeConnected_two_iff_forall_not_isBridge.mp hvertex.isEdgeConnected s(uC, vC)) hbridge

/-- In an acyclic simple graph, the endpoints of every edge form a block. -/
theorem IsAcyclic.isBlock_pair (hG : G.IsAcyclic) (h : G.Adj u v) :
    G.IsBlock ({u, v} : Set V) :=
  (isAcyclic_iff_forall_adj_isBridge.mp hG h).isBlock_pair h

/-- Every nonsingleton block in an acyclic graph is the endpoint set of one of its edges. -/
theorem IsAcyclic.exists_adj_pair_of_isBlock (hG : G.IsAcyclic) (hB : G.IsBlock B)
    (hB' : B.Nontrivial) : ∃ u v, G.Adj u v ∧ B = {u, v} := by
  obtain ⟨u, huB, v, hvB, huv⟩ := hB'
  obtain ⟨x, hxB, hadj⟩ := hB.exists_adj_of_mem_of_ne huB hvB huv
  have hpair : G.IsBlock ({u, x} : Set V) := hG.isBlock_pair hadj
  have hpairB : ({u, x} : Set V) ⊆ B := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact huB
    · exact Set.mem_singleton_iff.mp hy ▸ hxB
  exact ⟨u, x, hadj,
    (hpair.eq_of_subset hB.connected hB.not_isCutVertex hpairB).symm⟩

/-- The blocks of an acyclic graph are exactly the singleton sets of its isolated vertices and
the endpoint sets of its edges. -/
theorem IsAcyclic.isBlock_iff_exists_isIsolated_eq_singleton_or_exists_adj_eq_pair
    (hG : G.IsAcyclic) :
    G.IsBlock B ↔
      (∃ v, G.IsIsolated v ∧ B = {v}) ∨ ∃ u v, G.Adj u v ∧ B = {u, v} := by
  constructor
  · intro hB
    by_cases hB' : B.Nontrivial
    · exact Or.inr (hG.exists_adj_pair_of_isBlock hB hB')
    · obtain ⟨v, hvB⟩ := hB.nonempty
      have hBv : B = {v} := (Set.not_nontrivial_iff.mp hB').eq_singleton_of_mem hvB
      exact Or.inl ⟨v, (G.isBlock_singleton_iff_isIsolated v).mp (hBv ▸ hB), hBv⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · exact (G.isBlock_singleton_iff_isIsolated v).mpr hv
    · exact hG.isBlock_pair huv

end SimpleGraph

namespace TauCeti

open Set SimpleGraph

/-- The blocks of a path with at least two vertices are exactly the endpoint sets of its
consecutive edges. -/
theorem isBlock_pathGraph_iff_exists_eq_pair {n : ℕ} {B : Set (Fin (n + 2))} :
    (pathGraph (n + 2)).IsBlock B ↔
      ∃ i : Fin (n + 1), B = {i.castSucc, i.succ} := by
  constructor
  · intro hB
    have hacyclic := isAcyclic_pathGraph (n + 2)
    rcases hacyclic.isBlock_iff_exists_isIsolated_eq_singleton_or_exists_adj_eq_pair.mp hB with
      ⟨v, hv, -⟩ | ⟨u, v, huv, hBpair⟩
    · exact ((preconnected_pathGraph (n + 2)).not_isIsolated v hv).elim
    · have ordered {u v : Fin (n + 2)} (huv : u.val + 1 = v.val)
          (hBpair : B = {u, v}) : ∃ i : Fin (n + 1), B = {i.castSucc, i.succ} := by
        let i : Fin (n + 1) := ⟨u, by omega⟩
        refine ⟨i, ?_⟩
        have hu : u = i.castSucc := Fin.ext rfl
        have hv : v = i.succ := Fin.ext huv.symm
        simpa only [hu, hv] using hBpair
      rcases pathGraph_adj.mp huv with huv | hvu
      · exact ordered huv hBpair
      · exact ordered hvu (hBpair.trans (pair_comm u v))
  · rintro ⟨i, rfl⟩
    exact (isAcyclic_pathGraph (n + 2)).isBlock_pair
      (pathGraph_adj.mpr (Or.inl rfl))

end TauCeti

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V} {B C : Set V} {u v : V}

/-! ### Intersections and edge uniqueness -/

private theorem IsBlock.not_isCutVertex_induce_union (hB : G.IsBlock B)
    (hC : G.IsBlock C) {u v : V} (huB : u ∈ B) (huC : u ∈ C)
    (hvB : v ∈ B) (hvC : v ∈ C) (huv : u ≠ v)
    (x : ↑(B ∪ C)) : ¬(G.induce (B ∪ C)).IsCutVertex x := by
  classical
  -- One of the two common vertices survives deletion of `x` and serves as a hub.
  obtain ⟨z, hzB, hzC, hzx⟩ : ∃ z, z ∈ B ∧ z ∈ C ∧ z ≠ x.val := by
    by_cases hxu : x.val = u
    · exact ⟨v, hvB, hvC, fun hvx ↦ huv (hxu.symm.trans hvx.symm)⟩
    · exact ⟨u, huB, huC, Ne.symm hxu⟩
  let zU : ↑(B ∪ C) := ⟨z, Or.inl hzB⟩
  -- Connect a vertex to the hub inside either block; the walk stays inside the union.
  have connect (a : ↑(B ∪ C)) (hax : a ≠ x) :
      ∃ p : (G.induce (B ∪ C)).Walk a zU,
        ∀ y ∈ p.support, y ≠ x := by
    have hax' : a.val ≠ x.val := fun h ↦ hax (Subtype.ext h)
    obtain ⟨p, hp⟩ : ∃ p : G.Walk a.val z, ∀ y ∈ p.support, y ∈ B ∪ C ∧ y ≠ x.val := by
      rcases a.property with haB | haC
      · obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected
          hB.not_isCutVertex haB hzB hax' hzx
        exact ⟨p, fun y hy ↦ ⟨Or.inl (hp y hy).1, (hp y hy).2⟩⟩
      · obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hC.connected
          hC.not_isCutVertex haC hzC hax' hzx
        exact ⟨p, fun y hy ↦ ⟨Or.inr (hp y hy).1, (hp y hy).2⟩⟩
    refine ⟨p.induce (B ∪ C) fun y hy ↦ (hp y hy).1, fun y hy hyx ↦ ?_⟩
    rw [Walk.support_induce, List.mem_attachWith] at hy
    exact (hp y hy).2 (congrArg Subtype.val hyx)
  rw [SimpleGraph.isCutVertex_def, Graph.isCutVertex_def]
  rintro ⟨a, b, hax, hbx, -, hn⟩
  obtain ⟨p, hp⟩ := connect a hax
  obtain ⟨q, hq⟩ := connect b hbx
  -- The two hub paths concatenate to a walk in the union avoiding the deleted vertex.
  apply hn
  apply Graph.reachable_deleteVerts_iff_exists_walk.mpr
  refine ⟨(p.append q.reverse).toGraph, by simp, ?_⟩
  intro y hy
  rw [Walk.support_toGraph, Walk.support_append] at hy
  simp only [List.mem_append] at hy
  simp only [Set.mem_singleton_iff]
  rcases hy with hy | hy
  · exact hp y hy
  · apply hq y
    have hy' : y ∈ q.reverse.support := List.mem_of_mem_tail hy
    rw [Walk.support_reverse] at hy'
    simpa using hy'

/-- Two distinct blocks meet in at most one vertex. -/
theorem IsBlock.inter_subsingleton (hB : G.IsBlock B) (hC : G.IsBlock C) (hBC : B ≠ C) :
    (B ∩ C).Subsingleton := by
  intro u hu v hv
  by_contra huv
  have hconn : (G.induce (B ∪ C)).Connected :=
    G.induce_union_connected hB.connected.preconnected hC.connected.preconnected
      ⟨u, hu.1, hu.2⟩
  have hcut : ∀ x, ¬(G.induce (B ∪ C)).IsCutVertex x := fun x ↦
    hB.not_isCutVertex_induce_union hC hu.1 hu.2 hv.1 hv.2 huv x
  have hBU : B = B ∪ C := hB.eq_of_subset hconn hcut Set.subset_union_left
  have hCU : C = B ∪ C := hC.eq_of_subset hconn hcut Set.subset_union_right
  exact hBC (hBU.trans hCU.symm)

/-- Two blocks containing the endpoints of the same edge are equal. -/
theorem IsBlock.eq_of_adj_mem (hB : G.IsBlock B) (hC : G.IsBlock C) (h : G.Adj u v)
    (huB : u ∈ B) (hvB : v ∈ B) (huC : u ∈ C) (hvC : v ∈ C) : B = C := by
  by_contra hBC
  exact h.ne (hB.inter_subsingleton hC hBC ⟨huB, huC⟩ ⟨hvB, hvC⟩)

/-- Every edge of a simple graph has both endpoints in a unique block. -/
theorem Adj.existsUnique_isBlock_superset_pair (h : G.Adj u v) :
    ∃! B, G.IsBlock B ∧ {u, v} ⊆ B := by
  obtain ⟨B, hB, huvB⟩ := h.exists_isBlock_superset_pair
  refine ⟨B, ⟨hB, huvB⟩, ?_⟩
  rintro C ⟨hC, huvC⟩
  exact hC.eq_of_adj_mem hB h (huvC (by simp)) (huvC (by simp))
    (huvB (by simp)) (huvB (by simp))

/-! ### Cut vertices and blocks -/

/-- A vertex lying in two distinct blocks has a neighbour in the first of them. -/
theorem IsBlock.exists_adj_of_ne (hB : G.IsBlock B) (hC : G.IsBlock C) (hBC : B ≠ C)
    (hvB : v ∈ B) (hvC : v ∈ C) : ∃ u ∈ B, G.Adj v u := by
  by_cases h : ∃ d ∈ B, d ≠ v
  · obtain ⟨d, hdB, hdv⟩ := h
    exact hB.exists_adj_of_mem_of_ne hvB hdB hdv.symm
  · -- Otherwise `B = {v}`, so `v` is isolated and `C = {v}` as well.
    simp only [not_exists, not_and, not_not] at h
    have hBv : B = {v} := Set.eq_singleton_iff_unique_mem.2 ⟨hvB, h⟩
    have hiso : G.IsIsolated v := (G.isBlock_singleton_iff_isIsolated v).1 (hBv ▸ hB)
    refine (hBC ?_).elim
    rw [hBv, eq_comm, Set.eq_singleton_iff_unique_mem]
    refine ⟨hvC, fun c hcC ↦ by_contra fun hcv ↦ ?_⟩
    obtain ⟨u, -, hvu⟩ := hC.exists_adj_of_mem_of_ne hvC hcC (Ne.symm hcv)
    exact hiso u hvu

/-- **Blocks are separated by their common vertex.** If `v` lies in two distinct blocks `B` and
`C`, then every walk from a vertex of `B` to a vertex of `C` passes through `v`. -/
theorem IsBlock.mem_support_of_ne (hB : G.IsBlock B) (hC : G.IsBlock C) (hBC : B ≠ C)
    (hvB : v ∈ B) (hvC : v ∈ C) {x y : V} (hxB : x ∈ B) (hyC : y ∈ C) (p : G.Walk x y) :
    v ∈ p.support := by
  classical
  by_contra hvp
  have hxv : x ≠ v := fun h ↦ hvp (h ▸ p.start_mem_support)
  obtain ⟨u, huB, hvu⟩ := hB.exists_adj_of_ne hC hBC hvB hvC
  obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
    huB hxB hvu.ne' hxv
  -- A path from `y` to `u` avoiding `v`, closed up by the edge `uv`, is an ear of `C`
  -- containing `u`; maximality of `C` then puts `u` in `B ∩ C`.
  have hvW : v ∉ (r.append p).bypass.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    intro h
    rcases (Walk.mem_support_append_iff r p).mp ((r.append p).support_bypass_subset_support h)
      with h | h
    · exact (hr v h).2 rfl
    · exact hvp h
  let P := (r.append p).bypass.reverse.concat hvu.symm
  have hP : P.IsPath := (r.append p).bypass_isPath.reverse.concat hvW hvu.symm
  have hconn : (G.induce (C ∪ {z | z ∈ P.support})).Connected :=
    induce_union_connected hC.connected.preconnected P.connected_induce_support.preconnected
      ⟨y, hyC, P.start_mem_support⟩
  have hCP := hC.eq_of_subset hconn
    (hP.not_isCutVertex_induce_union_support hC.connected hC.not_isCutVertex hyC hvC)
    Set.subset_union_left
  have huC : u ∈ C := hCP ▸ Or.inr (by simp [P, Walk.support_concat])
  exact hvu.ne (hB.inter_subsingleton hC hBC ⟨hvB, hvC⟩ ⟨huB, huC⟩)

/-- A vertex lying in two distinct blocks is a cut vertex. -/
theorem IsBlock.isCutVertex_of_ne (hB : G.IsBlock B) (hC : G.IsBlock C) (hBC : B ≠ C)
    (hvB : v ∈ B) (hvC : v ∈ C) : G.IsCutVertex v := by
  obtain ⟨u, huB, hvu⟩ := hB.exists_adj_of_ne hC hBC hvB hvC
  obtain ⟨w, hwC, hvw⟩ := hC.exists_adj_of_ne hB hBC.symm hvC hvB
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  exact ⟨u, w, hvu.ne', hvw.ne', hvu.symm.reachable.trans hvw.reachable,
    hB.mem_support_of_ne hC hBC hvB hvC huB hwC⟩

/-- A cut vertex lies in two distinct blocks. -/
theorem IsCutVertex.exists_isBlock_ne (h : G.IsCutVertex v) :
    ∃ B C, G.IsBlock B ∧ G.IsBlock C ∧ B ≠ C ∧ v ∈ B ∧ v ∈ C := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at h
  obtain ⟨u, w, huv, hwv, ⟨p⟩, hall⟩ := h
  -- A vertex `c ≠ v` reaching `v` reaches a neighbour of `v` along a walk avoiding `v`.
  have hnbr {c : V} (hc : G.Reachable c v) (hcv : c ≠ v) :
      ∃ a, G.Adj a v ∧ ∃ q : G.Walk c a, v ∉ q.support := by
    obtain ⟨p⟩ := hc
    let S : Set V := {y | ∃ q : G.Walk c y, v ∉ q.support}
    have hcS : c ∈ S := ⟨Walk.nil, by simpa using hcv.symm⟩
    have hvS : v ∉ S := fun ⟨q, hq⟩ ↦ hq q.end_mem_support
    obtain ⟨d, -, ⟨q, hq⟩, hd⟩ := p.exists_boundary_dart S hcS hvS
    refine ⟨d.fst, ?_, q, hq⟩
    by_cases hdv : d.snd = v
    · exact hdv ▸ d.adj
    · exact (hd ⟨q.concat d.adj, by simp [Walk.support_concat, hq, Ne.symm hdv]⟩).elim
  obtain ⟨a, hav, qa, hqa⟩ := hnbr ⟨p.takeUntil v (hall p)⟩ huv
  obtain ⟨b, hbv, qb, hqb⟩ := hnbr ⟨(p.dropUntil v (hall p)).reverse⟩ hwv
  obtain ⟨B, hB, havB⟩ := hav.exists_isBlock_superset_pair
  obtain ⟨C, hC, hbvC⟩ := hbv.exists_isBlock_superset_pair
  refine ⟨B, C, hB, hC, fun hBC ↦ ?_, havB (by simp), hbvC (by simp)⟩
  -- Inside a common block, `a` and `b` are joined avoiding `v`, so `u` reaches `w` avoiding `v`.
  subst hBC
  obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
    (havB (by simp)) (hbvC (by simp)) hav.ne hbv.ne
  have hv := hall ((qa.append r).append qb.reverse)
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
  rcases hv with (hv | hv) | hv
  · exact hqa hv
  · exact (hr v hv).2 rfl
  · exact hqb hv

/-- A block containing a non-isolated vertex contains a neighbour of that vertex. -/
theorem IsBlock.exists_adj_of_not_isIsolated_mem (hB : G.IsBlock B)
    (hv : ¬G.IsIsolated v) (hvB : v ∈ B) : ∃ u ∈ B, G.Adj v u := by
  classical
  -- Since `v` is not isolated, `B` is not the singleton block `{v}`.
  obtain ⟨d, hdB, hdv⟩ : ∃ d ∈ B, d ≠ v := by
    by_contra! h
    have hiso : G.IsIsolated v := (G.isBlock_singleton_iff_isIsolated v).1
      (Set.eq_singleton_iff_unique_mem.2 ⟨hvB, h⟩ ▸ hB)
    exact hv hiso
  obtain ⟨p⟩ := hB.connected.preconnected ⟨v, hvB⟩ ⟨d, hdB⟩
  have hp : ¬p.Nil := Walk.not_nil_of_ne fun h ↦ hdv (congrArg Subtype.val h).symm
  exact ⟨p.snd, p.snd.property, induce_adj.1 (Walk.adj_snd hp)⟩

/-- **Cut vertices and blocks.** A vertex is a cut vertex exactly when it lies
in two distinct blocks. -/
theorem isCutVertex_iff_exists_isBlock_ne :
    G.IsCutVertex v ↔ ∃ B C, G.IsBlock B ∧ G.IsBlock C ∧ B ≠ C ∧ v ∈ B ∧ v ∈ C :=
  ⟨IsCutVertex.exists_isBlock_ne, fun ⟨_, _, hB, hC, hBC, hvB, hvC⟩ ↦
    hB.isCutVertex_of_ne hC hBC hvB hvC⟩

/-- If `B₀` and `B₂` are exactly the two distinct blocks of a graph, a vertex is a cut vertex
exactly when it belongs to both blocks. -/
theorem isCutVertex_iff_mem_and_mem_of_forall_isBlock_eq
    (B₀ B₂ : Set V) (hB₀ : G.IsBlock B₀) (hB₂ : G.IsBlock B₂) (hne : B₀ ≠ B₂)
    (hblocks : ∀ ⦃B : Set V⦄, G.IsBlock B → B = B₀ ∨ B = B₂) {v : V} :
    G.IsCutVertex v ↔ v ∈ B₀ ∧ v ∈ B₂ := by
  constructor
  · intro hv
    obtain ⟨B, C, hB, hC, hBC, hvB, hvC⟩ := hv.exists_isBlock_ne
    rcases hblocks hB with rfl | rfl <;> rcases hblocks hC with rfl | rfl
    · exact (hBC rfl).elim
    · exact ⟨hvB, hvC⟩
    · exact ⟨hvC, hvB⟩
    · exact (hBC rfl).elim
  · rintro ⟨hv₀, hv₂⟩
    exact hB₀.isCutVertex_of_ne hB₂ hne hv₀ hv₂

/-- A vertex is not a cut vertex exactly when it lies in a unique block. -/
theorem not_isCutVertex_iff_existsUnique_isBlock_mem :
    ¬G.IsCutVertex v ↔ ∃! B, G.IsBlock B ∧ v ∈ B := by
  rw [isCutVertex_iff_exists_isBlock_ne]
  constructor
  · intro h
    obtain ⟨B, hB, hvB⟩ := G.exists_isBlock_mem v
    refine ⟨B, ⟨hB, hvB⟩, fun C ⟨hC, hvC⟩ ↦ by_contra fun hCB ↦ h ⟨C, B, hC, hB, hCB, hvC, hvB⟩⟩
  · rintro ⟨B, -, huniq⟩ ⟨C, D, hC, hD, hCD, hvC, hvD⟩
    exact hCD ((huniq C ⟨hC, hvC⟩).trans (huniq D ⟨hD, hvD⟩).symm)

/-! ### Blocks and 2-vertex-connectivity -/

/-- A block containing at least three vertices induces a 2-vertex-connected graph. -/
theorem IsBlock.isVertexConnected_two (hB : G.IsBlock B) (hcard : 3 ≤ B.encard) :
    (G.induce B).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff, ENat.card_coe_set_eq]
  exact ⟨hcard, hB.connected, hB.not_isCutVertex⟩

/-- The blocks with at least three vertices are exactly the maximal vertex sets inducing
2-vertex-connected subgraphs. -/
theorem isBlock_and_three_le_encard_iff_maximal_isVertexConnected_two :
    G.IsBlock B ∧ 3 ≤ B.encard ↔ Maximal (fun C ↦ (G.induce C).IsVertexConnected 2) B := by
  rw [maximal_subset_iff]
  constructor
  · rintro ⟨hB, hcard⟩
    refine ⟨hB.isVertexConnected_two hcard, fun C hC hBC ↦ ?_⟩
    have hC' := isVertexConnected_two_iff.mp hC
    exact hB.eq_of_subset hC'.2.1 hC'.2.2 hBC
  · rintro ⟨hB, hmax⟩
    have hB' := isVertexConnected_two_iff.mp hB
    refine ⟨isBlock_iff.mpr ⟨hB'.2.1, hB'.2.2, fun {C} hconn hcut hBC ↦ ?_⟩, ?_⟩
    · apply hmax
      · rw [isVertexConnected_two_iff, ENat.card_coe_set_eq]
        exact ⟨hB'.1.trans (Set.encard_le_encard hBC), hconn, hcut⟩
      · exact hBC
    · simpa using hB'.1

end SimpleGraph
