/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Finset.Sym

/-!
# Clique probabilities in the binomial random graph

A set `s` of vertices is a clique of `G(V, p)` with probability `p ^ C(#s, 2)`, one factor `p` for
each pair of distinct vertices of `s`. Two sets `s` and `t` are both cliques with probability
`p ^ (C(#s, 2) + C(#t, 2) - C(#(s ∩ t), 2))`, since the pairs that the two sets share are the pairs
of `s ∩ t`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_isClique`: a set of vertices is a clique with
  probability `p ^ C(#s, 2)`;
* `SimpleGraph.binomialRandom_real_setOf_isClique_and_isClique`: the probability that two sets
  are both cliques.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace SimpleGraph

variable {V : Type*} [Countable V] (p : I)

/-- A set `s` of vertices is a clique of `G(V, p)` with probability `p ^ C(#s, 2)`. -/
@[simp]
theorem binomialRandom_real_setOf_isClique (s : Finset V) :
    G(V, p).real {G | G.IsClique (s : Set V)} = (p : ℝ) ^ (#s).choose 2 := by
  classical
  have h := binomialRandom_real_setOf_subset_and_disjoint_edgeSet p
    (coe_filter_sym2_not_isDiag_subset_compl_diagSet s) (B := ∅) (by simp)
    (Finset.disjoint_empty_right _)
  rw [card_empty, pow_zero, mul_one, card_sym2_filter_not_isDiag] at h
  rw [← h]
  congr 1
  ext G
  simp [isClique_iff_filter_sym2_subset_edgeSet (s := s)]

/-- Two sets `s` and `t` of vertices are both cliques of `G(V, p)` with probability
`p ^ (C(#s, 2) + C(#t, 2) - C(#(s ∩ t), 2))`: the pairs shared by `s` and `t` are the pairs of
`s ∩ t`. -/
theorem binomialRandom_real_setOf_isClique_and_isClique [DecidableEq V] (s t : Finset V) :
    G(V, p).real {G | G.IsClique (s : Set V) ∧ G.IsClique (t : Set V)} =
      (p : ℝ) ^ ((#s).choose 2 + (#t).choose 2 - (#(s ∩ t)).choose 2) := by
  set E : Finset V → Finset (Sym2 V) := fun u ↦ {e ∈ u.sym2 | ¬e.IsDiag}
  have hset : {G : SimpleGraph V | G.IsClique (s : Set V) ∧ G.IsClique (t : Set V)} =
      {G | ((E s ∪ E t : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp only [E, isClique_iff_filter_sym2_subset_edgeSet, coe_union, Set.union_subset_iff,
      coe_empty, Set.empty_disjoint, and_true, Set.mem_ofPred_eq]
  have hsub : ((E s ∪ E t : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rw [coe_union]
    exact Set.union_subset (coe_filter_sym2_not_isDiag_subset_compl_diagSet s)
      (coe_filter_sym2_not_isDiag_subset_compl_diagSet t)
  rw [hset, binomialRandom_real_setOf_subset_and_disjoint_edgeSet p hsub (by simp)
    (Finset.disjoint_empty_right _), card_empty, pow_zero, mul_one, card_union]
  simp only [E, ← filter_sym2_not_isDiag_inter, card_sym2_filter_not_isDiag]

end SimpleGraph
