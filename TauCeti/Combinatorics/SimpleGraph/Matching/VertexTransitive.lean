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

An automorphism of a graph carries maximum matchings to maximum matchings, so in a
vertex-transitive graph either no vertex or every vertex is missed by some maximum matching. In
the second case a finite connected graph is factor-critical by Gallai's lemma
(`SimpleGraph.isFactorCriticalOn_univ_iff`). A graph with an odd number of vertices is always in
the second case, since a matching covers an even number of vertices. Hence in a connected
vertex-transitive graph of odd order, every vertex `v` is missed by a matching covering all the
other vertices.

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
missed by some maximum matching: an automorphism carrying the missed vertex to `v` carries the
maximum matching to one that misses `v`. -/
theorem IsVertexTransitive.exists_isMaximumMatching_notMem_verts (hvt : G.IsVertexTransitive)
    {M : G.Subgraph} (hM : M.IsMaximumMatching) {u : V} (hu : u ∉ M.verts) (v : V) :
    ∃ N : G.Subgraph, N.IsMaximumMatching ∧ v ∉ N.verts := by
  obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt u v
  refine ⟨M.map φ.toHom, (Iso.isMaximumMatching_map φ M).2 hM, ?_⟩
  rintro ⟨w, hw, hwu⟩
  exact hu (φ.injective hwu ▸ hw)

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
theorem exists_isMatching_verts_eq_compl_singleton [Fintype V] (hG : G.Connected)
    (hvt : IsVertexTransitive G) (hodd : Odd (Fintype.card V)) (v : V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v}ᶜ := by
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  -- A matching covers an even number of vertices, so `M` misses some vertex.
  obtain ⟨u, hu⟩ : ∃ u, u ∉ M.verts := by
    by_contra! h
    have h2 := hM.isMatching.ncard_verts
    rw [eq_univ_of_forall h, ncard_univ, Nat.card_eq_fintype_card] at h2
    exact Nat.not_even_iff_odd.2 hodd ⟨_, h2.trans (two_mul _)⟩
  obtain ⟨N, hN, hNv⟩ := (hvt.isFactorCriticalOn_univ hG hM hu).exists_isMatching (mem_univ v)
  exact ⟨N, hN, hNv.trans (compl_eq_univ_sdiff _).symm⟩

end SimpleGraph
