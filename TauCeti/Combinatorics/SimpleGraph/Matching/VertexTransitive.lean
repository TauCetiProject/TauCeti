/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic

/-!
# Matchings in vertex-transitive graphs

In a graph of odd order, every maximum matching misses at least one vertex because a matching
covers an even number of vertices. If the graph is vertex-transitive, an automorphism carries
such a matching to a maximum matching missing any prescribed vertex. If the graph is also
connected, Gallai's lemma (`SimpleGraph.isFactorCriticalOn_univ_iff`) implies that it is
factor-critical. Thus for each vertex there is a matching covering exactly the other vertices.

Consequently the set `D(G)` of vertices missed by some maximum matching is empty or the whole vertex
set of a vertex-transitive graph. If it is the whole vertex set of a finite connected graph, the
graph is factor-critical and so has odd order. Hence a finite connected vertex-transitive graph of
even order has a perfect matching.

## Main results

* `SimpleGraph.IsVertexTransitive.exists_isMaximumMatching_notMem_verts`: in a vertex-transitive
  graph in which some maximum matching misses a vertex, every vertex is missed by some maximum
  matching.
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ`: a finite connected vertex-transitive
  graph in which some maximum matching misses a vertex is factor-critical.
* `SimpleGraph.exists_isMatching_verts_eq_compl_singleton`: in a finite connected
  vertex-transitive graph with an odd number of vertices, every vertex is missed by a matching
  covering all the other vertices.
* `SimpleGraph.IsVertexTransitive.gallaiEdmondsD_eq_empty_or_eq_univ`: in a vertex-transitive
  graph, `D(G)` is empty or the whole vertex set.
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ_or_exists_isPerfectMatching`: a finite
  connected vertex-transitive graph is factor-critical or has a perfect matching.
* `SimpleGraph.exists_isPerfectMatching_of_isVertexTransitive`: a finite connected
  vertex-transitive graph with an even number of vertices has a perfect matching.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.5, p. 43 (the remark before Theorem 3.5.1).
* R. Diestel, *Graph Theory*, sixth edition (2025), Chapter 2, Exercise 19, p. 58.

The proofs were written with AI assistance (Claude).
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a vertex-transitive graph in which some maximum matching misses a vertex, every vertex is
missed by some maximum matching. -/
theorem IsVertexTransitive.exists_isMaximumMatching_notMem_verts (hvt : G.IsVertexTransitive)
    {M : G.Subgraph} (hM : M.IsMaximumMatching) {u : V} (hu : u ∉ M.verts) (v : V) :
    ∃ N : G.Subgraph, N.IsMaximumMatching ∧ v ∉ N.verts := by
  obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt u v
  refine ⟨M.map φ.toHom, (Iso.isMaximumMatching_map φ M).2 hM, ?_⟩
  simpa only [Subgraph.map_verts, Embedding.coe_toHom, RelIso.coe_toRelEmbedding,
    φ.injective.mem_set_image] using hu

/-- A finite connected vertex-transitive graph in which some maximum matching misses a vertex is
factor-critical. -/
theorem IsVertexTransitive.isFactorCriticalOn_univ [Finite V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) {M : G.Subgraph} (hM : M.IsMaximumMatching) {u : V} (hu : u ∉ M.verts) :
    G.IsFactorCriticalOn univ :=
  isFactorCriticalOn_univ_iff.2 ⟨hG, hvt.exists_isMaximumMatching_notMem_verts hM hu⟩

variable (G) in
/-- **Matchings in vertex-transitive graphs of odd order** (Godsil–Royle, §3.5). In a finite
connected vertex-transitive graph with an odd number of vertices, every vertex `v` is missed by a
matching that covers all the other vertices. -/
theorem exists_isMatching_verts_eq_compl_singleton (hG : G.Connected)
    (hvt : IsVertexTransitive G) (hodd : Odd (Nat.card V)) (v : V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v}ᶜ := by
  have : Finite V := Nat.finite_of_card_ne_zero hodd.pos.ne'
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  -- A matching covers an even number of vertices, so `M` misses some vertex.
  obtain ⟨u, hu⟩ : ∃ u, u ∉ M.verts := by
    by_contra! h
    have hp : M.IsPerfectMatching := ⟨hM.isMatching, h⟩
    let := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at hodd
    exact Nat.not_even_iff_odd.2 hodd hp.even_card
  obtain ⟨N, hN, hNv⟩ := (hvt.isFactorCriticalOn_univ hG hM hu).exists_isMatching (mem_univ v)
  exact ⟨N, hN, hNv.trans (compl_eq_univ_sdiff _).symm⟩

/-- In a vertex-transitive graph, the set `D(G)` of vertices missed by some maximum matching is
either empty or the whole vertex set. -/
theorem IsVertexTransitive.gallaiEdmondsD_eq_empty_or_eq_univ (hvt : G.IsVertexTransitive) :
    G.gallaiEdmondsD = ∅ ∨ G.gallaiEdmondsD = univ := by
  refine G.gallaiEdmondsD.eq_empty_or_nonempty.imp_right fun ⟨u, hu⟩ ↦
    eq_univ_of_forall fun v ↦ ?_
  obtain ⟨M, hM, hu⟩ := mem_gallaiEdmondsD_iff.mp hu
  exact mem_gallaiEdmondsD_iff.mpr (hvt.exists_isMaximumMatching_notMem_verts hM hu v)

/-- A finite connected vertex-transitive graph is factor-critical or has a perfect matching. -/
theorem IsVertexTransitive.isFactorCriticalOn_univ_or_exists_isPerfectMatching [Finite V]
    (hvt : G.IsVertexTransitive) (hconn : G.Connected) :
    G.IsFactorCriticalOn univ ∨ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rcases G.gallaiEdmondsD.eq_empty_or_nonempty with hD | ⟨u, hu⟩
  · exact .inr (gallaiEdmondsD_eq_empty_iff.mp hD)
  · -- Some maximum matching misses a vertex, so the graph is factor-critical.
    obtain ⟨M, hM, hu⟩ := mem_gallaiEdmondsD_iff.mp hu
    exact .inl (hvt.isFactorCriticalOn_univ hconn hM hu)

/-- A finite connected vertex-transitive graph with an even number of vertices has a perfect
matching. -/
theorem exists_isPerfectMatching_of_isVertexTransitive [Finite V] (hvt : G.IsVertexTransitive)
    (hconn : G.Connected) (heven : Even (Nat.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine (hvt.isFactorCriticalOn_univ_or_exists_isPerfectMatching hconn).resolve_left fun h ↦ ?_
  rw [← Nat.not_odd_iff_even, ← ncard_univ] at heven
  exact heven (h.odd_ncard (toFinite _))

end SimpleGraph
