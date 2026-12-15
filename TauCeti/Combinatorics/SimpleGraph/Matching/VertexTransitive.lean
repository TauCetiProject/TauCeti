/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# Perfect matchings in vertex-transitive graphs

A finite connected vertex-transitive graph with an even number of vertices has a perfect matching,
and one with an odd number of vertices is factor-critical: deleting any one vertex leaves a graph
with a perfect matching.

An automorphism maps maximum matchings to maximum matchings, so the set `D(G)` of vertices missed
by some maximum matching is invariant under automorphisms. In a vertex-transitive graph it is
therefore empty or the whole vertex set. If it is empty, every maximum matching is perfect. If it is
the whole vertex set, the graph is connected and every vertex is missed by some maximum matching,
so the graph is factor-critical by Gallai's lemma, and its order is odd.

## Main results

* `SimpleGraph.IsVertexTransitive.gallaiEdmondsD_eq_empty_or_eq_univ`: in a vertex-transitive
  graph, `D(G)` is empty or the whole vertex set.
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ_or_exists_isPerfectMatching`: a finite
  connected vertex-transitive graph is factor-critical or has a perfect matching.
* `SimpleGraph.exists_isPerfectMatching_of_isVertexTransitive`: a finite connected
  vertex-transitive graph with an even number of vertices has a perfect matching.
* `SimpleGraph.IsVertexTransitive.isFactorCriticalOn_univ`: a finite connected vertex-transitive
  graph with an odd number of vertices is factor-critical.

## References

* R. Diestel, *Graph Theory*, sixth edition (2025), Chapter 2, Exercise 19, p. 58.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a vertex-transitive graph, the set `D(G)` of vertices missed by some maximum matching is
either empty or the whole vertex set. -/
theorem IsVertexTransitive.gallaiEdmondsD_eq_empty_or_eq_univ (hvt : G.IsVertexTransitive) :
    G.gallaiEdmondsD = ∅ ∨ G.gallaiEdmondsD = univ := by
  refine G.gallaiEdmondsD.eq_empty_or_nonempty.imp_right fun ⟨v, hv⟩ ↦ eq_univ_of_forall fun w ↦ ?_
  obtain ⟨f, rfl⟩ := isVertexTransitive_iff.mp hvt v w
  exact f.apply_mem_gallaiEdmondsD_iff.mpr hv

variable [Finite V]

/-- A finite connected vertex-transitive graph is factor-critical or has a perfect matching. -/
theorem IsVertexTransitive.isFactorCriticalOn_univ_or_exists_isPerfectMatching
    (hvt : G.IsVertexTransitive) (hconn : G.Connected) :
    G.IsFactorCriticalOn univ ∨ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rcases hvt.gallaiEdmondsD_eq_empty_or_eq_univ with hD | hD
  · exact .inr (gallaiEdmondsD_eq_empty_iff.mp hD)
  · -- Every vertex is missed by some maximum matching, so Gallai's lemma applies.
    exact .inl <| isFactorCriticalOn_univ_iff.mpr
      ⟨hconn, fun v ↦ mem_gallaiEdmondsD_iff.mp (hD ▸ mem_univ v)⟩

/-- A finite connected vertex-transitive graph with an even number of vertices has a perfect
matching. -/
theorem exists_isPerfectMatching_of_isVertexTransitive (hvt : G.IsVertexTransitive)
    (hconn : G.Connected) (heven : Even (Nat.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine (hvt.isFactorCriticalOn_univ_or_exists_isPerfectMatching hconn).resolve_left fun h ↦ ?_
  rw [← Nat.not_odd_iff_even, ← ncard_univ] at heven
  exact heven (h.odd_ncard (toFinite _))

/-- A finite connected vertex-transitive graph with an odd number of vertices is factor-critical:
deleting any one of its vertices leaves a graph with a perfect matching. -/
theorem IsVertexTransitive.isFactorCriticalOn_univ (hvt : G.IsVertexTransitive)
    (hconn : G.Connected) (hodd : Odd (Nat.card V)) : G.IsFactorCriticalOn univ := by
  refine (hvt.isFactorCriticalOn_univ_or_exists_isPerfectMatching hconn).resolve_right
    fun ⟨M, hM⟩ ↦ ?_
  have := hM.two_mul_ncard_edgeSet
  obtain ⟨m, hm⟩ := hodd
  omega

end SimpleGraph
