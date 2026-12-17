/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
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
leaves `K` is a bridge. So `|∂K| ≥ 3`. The boundaries of distinct components are disjoint and lie
in the boundary of the complement of `U`, which has at most `3|U|` pairs. Hence
`3·o(G − U) ≤ 3|U|`.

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
  set H := (⊤ : G.Subgraph).deleteVerts U
  -- The vertex set of a component of `G − U`, as a finset of vertices of `G`.
  let S : H.coe.ConnectedComponent → Finset V := ConnectedComponent.vertsFinset
  have hmemS {c v} : v ∈ S c ↔ v ∈ Subtype.val '' c.supp := ConnectedComponent.mem_vertsFinset
  -- Every edge that leaves the vertex set of a component of `G − U` ends in `U`.
  have hsub (c) : G.edgeBoundary (S c) ⊆ G.edgeBoundary U.toFinsetᶜ := by
    rintro ⟨a, b⟩ hab
    rw [mk_mem_edgeBoundary, hmemS, hmemS] at hab
    obtain ⟨ha, hb', hadj⟩ := hab
    obtain ⟨haH, rfl⟩ := ConnectedComponent.mem_image_val_supp_iff.1 ha
    have haU : a ∉ U := by simpa [H] using haH
    refine mk_mem_edgeBoundary.2 ⟨by simpa using haU, ?_, hadj⟩
    simp only [mem_compl, Set.mem_toFinset, not_not]
    by_contra hbU
    have hbH : b ∈ H.verts := by simpa [H] using hbU
    exact hb' (ConnectedComponent.mem_image_val_supp_iff.2 ⟨hbH, ConnectedComponent.eq.2
      (Adj.reachable (by simpa [H, haU, hbU] using hadj.symm))⟩)
  -- An odd component has at least three pairs in its edge boundary.
  have h3le (c) (hc : c ∈ H.coe.oddComponents) : 3 ≤ #(G.edgeBoundary (S c)) := by
    have hcoe : (S c : Set V) = Subtype.val '' c.supp := c.coe_vertsFinset
    have hcard : #(S c) = c.supp.ncard := by
      rw [← Set.ncard_coe_finset, hcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
    refine three_le_card_edgeBoundary_of_odd_degree (fun v _ ↦ by convert hodd v) hb ?_
    simpa only [oddComponents, Set.mem_ofPred_eq, hcard] using hc
  have hdisj : (H.coe.oddComponents.toFinset : Set _).PairwiseDisjoint
      fun c ↦ G.edgeBoundary (S c) := by
    intro c _ d _ hcd
    refine Finset.disjoint_left.2 fun p hpc hpd ↦ hcd ?_
    exact ConnectedComponent.eq_of_mem_image_val_supp (hmemS.1 (mem_edgeBoundary.1 hpc).1)
      (hmemS.1 (mem_edgeBoundary.1 hpd).1)
  have hU := IsRegularOfDegree.mul_card_eq_card_interedges_add_card_edgeBoundary (k := 3)
    (fun v ↦ by convert h3.degree_eq v) U.toFinset
  rw [numOddComponents_def, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 3)
  calc 3 * #H.coe.oddComponents.toFinset = ∑ c ∈ H.coe.oddComponents.toFinset, 3 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ H.coe.oddComponents.toFinset, #(G.edgeBoundary (S c)) :=
        sum_le_sum fun c hc ↦ h3le c (Set.mem_toFinset.1 hc)
    _ = #(H.coe.oddComponents.toFinset.biUnion fun c ↦ G.edgeBoundary (S c)) :=
        (card_biUnion hdisj).symm
    _ ≤ #(G.edgeBoundary U.toFinsetᶜ) := card_le_card (biUnion_subset.2 fun c _ ↦ hsub c)
    _ ≤ 3 * #U.toFinset := by rw [card_edgeBoundary_compl]; omega

/-- **Petersen's theorem**: a finite `3`-regular graph in which no edge is a bridge has a perfect
matching. The graph need not be connected. -/
theorem exists_isPerfectMatching_of_isRegularOfDegree_three (h3 : G.IsRegularOfDegree 3)
    (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) : ∃ M : G.Subgraph, M.IsPerfectMatching :=
  tutte.2 fun U hU ↦ (isTutteViolator_iff_ncard_lt_numOddComponents.1 hU).not_ge
    (numOddComponents_le_ncard_of_isRegularOfDegree_three h3 hb U)

end SimpleGraph
