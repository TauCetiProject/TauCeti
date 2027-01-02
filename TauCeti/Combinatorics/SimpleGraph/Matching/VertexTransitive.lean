/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Extendable
public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.EdgeConnectivity

/-!
# Matchings in vertex-transitive graphs

In a graph of odd order, every maximum matching misses at least one vertex because a matching
covers an even number of vertices. If the graph is vertex-transitive, an automorphism carries
such a matching to a maximum matching missing any prescribed vertex. If the graph is also
connected, Gallai's lemma (`SimpleGraph.isFactorCriticalOn_univ_iff`) implies that it is
factor-critical. Thus for each vertex there is a matching covering exactly the other vertices.

Every edge of a finite connected vertex-transitive graph lies in a maximum matching. By Mader's
theorem (`SimpleGraph.IsVertexTransitive.degree_le_card_edgeBoundary`) every nonempty proper
vertex set has at least `deg v` boundary edges, so for even order every edge lies in a perfect
matching (`SimpleGraph.exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary`). If
instead some maximum matching misses a vertex, the graph is factor-critical: for an edge `uv` some
maximum matching misses exactly `u`, and trading the edge at `v` for `uv`
(`SimpleGraph.Subgraph.IsMaximumMatching.exists_exchange`) gives a maximum matching through `uv`.

Moreover, the set `D(G)` of vertices missed by some maximum matching is empty or the whole
vertex set of a vertex-transitive graph. If it is the whole vertex set of a finite connected graph,
the graph is factor-critical and so has odd order. Hence a finite connected vertex-transitive graph
of even order has a perfect matching.

## Main results

* `SimpleGraph.IsVertexTransitive.exists_isMaximumMatching_notMem_verts`: in a vertex-transitive
  graph in which some maximum matching misses a vertex, every vertex is missed by some maximum
  matching.
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ`: a finite connected vertex-transitive
  graph in which some maximum matching misses a vertex is factor-critical.
* `SimpleGraph.exists_isMatching_verts_eq_compl_singleton`: in a finite connected
  vertex-transitive graph with an odd number of vertices, every vertex is missed by a matching
  covering all the other vertices.
* `SimpleGraph.IsVertexTransitive.exists_isPerfectMatching_adj`: in a finite connected
  vertex-transitive graph of even order, every edge lies in a perfect matching.
* `SimpleGraph.exists_maximum_matching_mem_edgeSet`: in a finite connected vertex-transitive graph,
  every edge lies in a maximum matching.
* `SimpleGraph.IsVertexTransitive.gallaiEdmondsD_eq_empty_or_eq_univ`: in a vertex-transitive
  graph, `D(G)` is empty or the whole vertex set; if the order is odd, it is the whole vertex set
  (`SimpleGraph.IsVertexTransitive.gallaiEdmondsD_eq_univ_of_odd`).
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ_or_exists_isPerfectMatching`: a finite
  connected vertex-transitive graph is factor-critical or has a perfect matching.
* `SimpleGraph.exists_isPerfectMatching_of_isVertexTransitive`: a finite connected
  vertex-transitive graph with an even number of vertices has a perfect matching.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.5, p. 43 (the remark before Theorem 3.5.1) and Theorem 3.5.1.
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

/-- In a vertex-transitive graph, the set `D(G)` of vertices missed by some maximum matching is
either empty or the whole vertex set. -/
theorem IsVertexTransitive.gallaiEdmondsD_eq_empty_or_eq_univ (hvt : G.IsVertexTransitive) :
    G.gallaiEdmondsD = ∅ ∨ G.gallaiEdmondsD = univ := by
  refine G.gallaiEdmondsD.eq_empty_or_nonempty.imp_right fun ⟨u, hu⟩ ↦
    eq_univ_of_forall fun v ↦ ?_
  obtain ⟨M, hM, hu⟩ := mem_gallaiEdmondsD_iff.mp hu
  exact mem_gallaiEdmondsD_iff.mpr (hvt.exists_isMaximumMatching_notMem_verts hM hu v)

/-- In a vertex-transitive graph of odd order, connected or not, every vertex is missed by some
maximum matching. -/
theorem IsVertexTransitive.gallaiEdmondsD_eq_univ_of_odd (hvt : G.IsVertexTransitive)
    (hodd : Odd (Nat.card V)) : G.gallaiEdmondsD = univ := by
  have : Finite V := Nat.finite_of_card_ne_zero hodd.pos.ne'
  refine hvt.gallaiEdmondsD_eq_empty_or_eq_univ.resolve_left fun h ↦ ?_
  obtain ⟨M, hM⟩ := gallaiEdmondsD_eq_empty_iff.mp h
  exact Nat.not_odd_iff_even.mpr ⟨_, (hM.two_mul_ncard_edgeSet.symm.trans (two_mul _))⟩ hodd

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
  have hD := hvt.gallaiEdmondsD_eq_univ_of_odd hodd
  obtain ⟨N, hN, hNv⟩ := (isFactorCriticalOn_univ_iff.2 ⟨hG, fun v ↦
    mem_gallaiEdmondsD_iff.1 (hD ▸ mem_univ v)⟩).exists_isMatching (mem_univ v)
  exact ⟨N, hN, hNv.trans (compl_eq_univ_sdiff _).symm⟩

/-- In a finite preconnected (for instance connected) vertex-transitive graph of even order,
every edge `uv` lies in a perfect matching. -/
theorem IsVertexTransitive.exists_isPerfectMatching_adj [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hG : G.Preconnected) (heven : Even (Nat.card V)) {u v : V}
    (huv : G.Adj u v) : ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at heven
  refine exists_isPerfectMatching_adj_of_maxDegree_le_card_edgeBoundary
    (fun S hS hS' ↦ ?_) heven huv
  have : Nonempty V := ⟨u⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  rw [hw]
  exact hvt.degree_le_card_edgeBoundary hG hS hS' w

/-- **Every edge lies in a maximum matching** (Godsil–Royle, Theorem 3.5.1). In a finite
connected vertex-transitive graph, every edge `e` lies in a matching with the largest number of
edges. -/
theorem exists_maximum_matching_mem_edgeSet [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hvt : IsVertexTransitive G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ M : G.Subgraph, M.IsMatching ∧ e ∈ M.edgeSet ∧
      ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard := by
  induction e using Sym2.ind with
  | _ u v => ?_
  rw [mem_edgeSet] at he
  suffices ∃ M : G.Subgraph, M.IsMaximumMatching ∧ M.Adj u v by
    obtain ⟨M, hM, huv⟩ := this
    exact ⟨M, hM.isMatching, huv, fun M' hM' ↦ hM.le_ncard_edgeSet hM' (toFinite _)⟩
  obtain ⟨N, hN⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  by_cases hmiss : ∃ w, w ∉ N.verts
  · -- `G` is factor-critical: some maximum matching misses exactly `u`; trade its edge at `v`.
    obtain ⟨w, hw⟩ := hmiss
    obtain ⟨N', hN', hN'v⟩ :=
      (hvt.isFactorCriticalOn_univ hG hN hw).exists_isMatching (mem_univ u)
    have hN'max : N'.IsMaximumMatching := by
      refine hN'.isMaximumMatching_of_ncard_verts_le hN (toFinite _) ?_
      rw [hN'v, ncard_sdiff_singleton_of_mem (mem_univ u),
        ← ncard_sdiff_singleton_of_mem (mem_univ w)]
      exact ncard_le_ncard fun x hx ↦ ⟨mem_univ x, fun h ↦ hw (h ▸ hx)⟩
    have hu : u ∉ N'.verts := by simp [hN'v]
    obtain ⟨z, hz, -⟩ := hN' (by simp [hN'v, he.ne.symm] : v ∈ N'.verts)
    obtain ⟨M, hM, -, hMe⟩ := hN'max.exists_exchange hu he hz
    refine ⟨M, hM, ?_⟩
    rw [← Subgraph.mem_edgeSet, hMe, mem_symmDiff]
    exact .inr ⟨by simp, fun h ↦ hu (Subgraph.mem_edgeSet.1 h).fst_mem⟩
  · -- Every maximum matching is perfect, so the order is even.
    push Not at hmiss
    have := Fintype.ofFinite V
    have heven : Even (Nat.card V) := by
      rw [Nat.card_eq_fintype_card]
      exact Subgraph.IsPerfectMatching.even_card
        ⟨hN.isMatching, Subgraph.isSpanning_iff.2 (Set.eq_univ_of_forall hmiss)⟩
    obtain ⟨M, hM, huv⟩ := hvt.exists_isPerfectMatching_adj hG.preconnected heven he
    exact ⟨M, hM.isMaximumMatching, huv⟩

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
