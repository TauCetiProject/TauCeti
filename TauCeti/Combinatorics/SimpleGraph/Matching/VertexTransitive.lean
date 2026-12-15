/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# Matchings in vertex-transitive graphs

In a graph of odd order, every maximum matching misses at least one vertex because a matching
covers an even number of vertices. If the graph is vertex-transitive, an automorphism carries
such a matching to a maximum matching missing any prescribed vertex. If the graph is also
connected, Gallai's lemma (`SimpleGraph.isFactorCriticalOn_univ_iff`) implies that it is
factor-critical. Thus for each vertex there is a matching covering exactly the other vertices.

## Main results

* `SimpleGraph.IsVertexTransitive.exists_isMaximumMatching_notMem_verts`: in a vertex-transitive
  graph in which some maximum matching misses a vertex, every vertex is missed by some maximum
  matching.
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ`: a finite connected vertex-transitive
  graph in which some maximum matching misses a vertex is factor-critical.
* `SimpleGraph.exists_isMatching_verts_eq_compl_singleton`: in a finite connected
  vertex-transitive graph with an odd number of vertices, every vertex is missed by a matching
  covering all the other vertices.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.5, p. 43 (the remark before Theorem 3.5.1).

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
  rw [Subgraph.map_verts]
  change φ.toEquiv u ∉ φ.toEquiv '' M.verts
  simpa only [Set.mem_image_equiv, Equiv.symm_apply_apply] using hu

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

end SimpleGraph
