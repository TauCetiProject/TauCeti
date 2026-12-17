/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

import TauCeti.Combinatorics.SimpleGraph.Isoperimetric

/-!
# Petersen's theorem

A finite simple graph in which every vertex has degree `3` and no edge is a bridge has a perfect
matching. The graph need not be connected.

The proof checks Tutte's condition (Mathlib's `SimpleGraph.tutte`): for every set `U` of vertices,
the number `o(G − U)` of odd components of `G − U` is at most `|U|`. Let `K` be the vertex set of
an odd component of `G − U`. An edge that leaves `K` ends in `U`. Counting edge ends at the
vertices of `K` gives `3|K| = (ordered adjacent pairs inside K) + |∂K|`, where the first number is
even, so the edge boundary `∂K` has odd size. It does not have size `1`, since a single edge that
leaves `K` is a bridge. So `|∂K| ≥ 3`. The boundaries of distinct components are disjoint and
their pairs end in `U`, so together they have at most `3|U|` pairs
(`SimpleGraph.sum_card_edgeBoundary_le`). Hence `3·o(G − U) ≤ 3|U|`.

## Main statements

* `SimpleGraph.numOddComponents_le_ncard_of_isRegularOfDegree_three`: in a finite `3`-regular
  graph without bridges, `o(G − U) ≤ |U|` for every set `U` of vertices.
* `SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_three`: **Petersen's theorem**.

## References

* Petersen (1891).
* R. Diestel, *Graph Theory*, sixth edition, 2025, Corollary 2.2.2 and its proof, p. 45.
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of March 23,
  2017, Exercise 5.2, p. 80.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]

/-- In a finite `3`-regular graph without bridges, deleting a set `U` of vertices leaves at most
`|U|` connected components of odd size. -/
theorem numOddComponents_le_ncard_of_isRegularOfDegree_three (h3 : G.IsRegularOfDegree 3)
    (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) (U : Set V) : G.numOddComponents U ≤ U.ncard := by
  classical
  cases nonempty_fintype V
  -- The lemmas on `edgeBoundary` take the degrees for the instance of `G.LocallyFinite` that
  -- `Fintype V` and `DecidableRel G.Adj` give. Each `convert` below identifies it with the given
  -- instance: `Fintype` is a subsingleton.
  have hodd (v : V) : Odd (G.degree v) := by rw [h3.degree_eq]; decide
  -- The vertex sets of the odd components of `G − U`; an edge leaving one of them ends in `U`.
  obtain ⟨O, hO, hOdisj, hOS⟩ := G.exists_finset_oddComponents U
  -- An odd component has at least three pairs in its edge boundary.
  have hlow : #O • 3 ≤ ∑ S ∈ O, #(G.edgeBoundary S) :=
    card_nsmul_le_sum _ _ _ fun S hS ↦
      three_le_card_edgeBoundary_of_odd_degree (fun v _ ↦ by convert hodd v) hb (hOS S hS).1
  -- The boundaries are disjoint and end in `U`, so they have at most `Δ(G) |U| ≤ 3 |U|` pairs.
  have hup := sum_card_edgeBoundary_le (G := G) O id hOdisj U.toFinset ∅
    fun S hS x y hx hy hxy hyU ↦ absurd ((hOS S hS).2 x y hx hy hxy) (by simpa using hyU)
  have hΔ : G.maxDegree ≤ 3 :=
    G.maxDegree_le_of_forall_degree_le 3 fun v ↦ by convert (h3.degree_eq v).le
  have h := Nat.mul_le_mul_right #U.toFinset hΔ
  simp only [smul_eq_mul, id, card_empty, add_zero] at hlow hup
  rw [← hO, Set.ncard_eq_toFinset_card']
  omega

/-- **Petersen's theorem**: a finite `3`-regular graph in which no edge is a bridge has a perfect
matching. The graph need not be connected. -/
theorem exists_isPerfectMatching_of_isRegularOfDegree_three (h3 : G.IsRegularOfDegree 3)
    (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) : ∃ M : G.Subgraph, M.IsPerfectMatching :=
  tutte.2 fun U hU ↦ (isTutteViolator_iff_ncard_lt_numOddComponents.1 hU).not_ge
    (numOddComponents_le_ncard_of_isRegularOfDegree_three h3 hb U)

end SimpleGraph
