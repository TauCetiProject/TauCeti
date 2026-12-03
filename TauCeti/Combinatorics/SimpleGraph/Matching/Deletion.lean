/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial

import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

/-!
# Vertex deletion for the matching polynomial

A matching either misses a chosen vertex or uses exactly one edge incident to it. Removing that
edge leaves a matching avoiding both endpoints. This gives the vertex-deletion recurrence for
the matching polynomial, the basic reduction used to compare a graph with its path tree.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8,
  Theorem 2.1(c).
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

open Classical in
private theorem sum_matchingPolynomial_summand_of_adj [Finite V]
    [Fintype {M : G.Subgraph // M.IsMatching}] (huv : G.Adj u v) :
    (∑ M : {M : G.Subgraph // M.IsMatching}, if M.val.Adj u v then
      C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard) else 0) =
      -(G.induce ({u, v}ᶜ : Set V)).matchingPolynomial := by
  classical
  rw [← finsum_eq_sum_of_fintype]
  simp_rw [← finsum_eq_if]
  rw [← finsum_subtype_eq_finsum_cond,
    ← finsum_comp_equiv (matchingContainingEdgeEquiv huv), matchingPolynomial_induce,
    ← finsum_subtype_eq_finsum_cond, ← finsum_neg_distrib]
  refine finsum_congr fun M ↦ ?_
  have hnot : s(u, v) ∉ M.val.val.edgeSet := by
    intro h
    exact M.property (Subgraph.mem_edgeSet.1 h).fst_mem (by simp)
  have hcard : (M.val.val ⊔ G.subgraphOfAdj huv).edgeSet.ncard =
      M.val.val.edgeSet.ncard + 1 := by
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
      Set.ncard_insert_of_notMem hnot]
  rw [matchingContainingEdgeEquiv_apply_coe_coe, hcard]
  have hexp : Nat.card V - 2 * (M.val.val.edgeSet.ncard + 1) =
      Nat.card V - 2 - 2 * M.val.val.edgeSet.ncard := by omega
  simp [hexp, Set.ncard_compl, Set.ncard_pair huv.ne, pow_succ]

open Classical in
private theorem sum_matchingPolynomial_summand_of_notMem [Finite V] (G : SimpleGraph V) (u : V)
    [Fintype {M : G.Subgraph // M.IsMatching}] :
    (∑ M : {M : G.Subgraph // M.IsMatching}, if u ∉ M.val.verts then
      C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard) else 0) =
      X * (G.induce ({u}ᶜ : Set V)).matchingPolynomial := by
  classical
  simp only [matchingPolynomial_induce, finsum_eq_if, finsum_eq_sum_of_fintype,
    Set.subset_compl_singleton_iff, Finset.mul_sum]
  have hs : ({u}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton]
  rw [hs]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hu : u ∉ M.val.verts
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    have hbound : 2 * M.val.edgeSet.ncard < Nat.card V := by
      rw [← M.property.ncard_verts]
      exact Set.ncard_lt_card fun h ↦ hu (h ▸ Set.mem_univ u)
    have hexp : Nat.card V - 2 * M.val.edgeSet.ncard =
        (Nat.card V - 1 - 2 * M.val.edgeSet.ncard) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · simp [hu]

open Classical in
private theorem matching_summand_partition (G : SimpleGraph V) (u : V)
    [Fintype (G.neighborSet u)]
    (M : {M : G.Subgraph // M.IsMatching}) (a : ℤ[X]) :
    a = (if u ∉ M.val.verts then a else 0) +
      ∑ w : G.neighborSet u, if M.val.Adj u w then a else 0 := by
  classical
  by_cases hu : u ∉ M.val.verts
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    have hn (w : G.neighborSet u) : ¬M.val.Adj u w := fun h ↦ hu h.fst_mem
    simp [hn]
  · obtain ⟨w, huw, hw⟩ := M.property (not_not.1 hu)
    let w' : G.neighborSet u := ⟨w, M.val.adj_sub huw⟩
    rw [ite_eq_right hu, zero_add, Finset.sum_eq_single w']
    · simp [w', huw]
    · intro b _ hb
      rw [ite_eq_right]
      exact fun h ↦ hb (Subtype.ext (hw b h))
    · simp

/-- The vertex-deletion recurrence: matchings either miss `u` or contain its unique incident
matching edge `uw`. The latter contribute the negative matching polynomial with both endpoints
deleted. -/
theorem matchingPolynomial_eq_X_mul_sub_sum [Finite V] (G : SimpleGraph V) (u : V)
    [Fintype (G.neighborSet u)] :
    G.matchingPolynomial = X * (G.induce ({u}ᶜ : Set V)).matchingPolynomial -
      ∑ w : G.neighborSet u, (G.induce ({u, w.val}ᶜ : Set V)).matchingPolynomial := by
  classical
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  rw [matchingPolynomial_eq_finsum, finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl fun M _ ↦ matching_summand_partition G u M _]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [sum_matchingPolynomial_summand_of_notMem G u]
  have hedge (w : G.neighborSet u) := sum_matchingPolynomial_summand_of_adj w.property
  simp_rw [hedge]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

end SimpleGraph
