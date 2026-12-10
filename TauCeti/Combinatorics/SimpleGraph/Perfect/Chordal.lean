/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Order
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy

/-!
# Chordal graphs are perfect

A graph with a perfect elimination ordering `σ` can be coloured with as many colours as its clique
number. Every nonempty finite set `s` of vertices has a vertex `v` that comes first in `σ` among
the vertices of `s`. The neighbours of `v` in `s` come after `v`, so together with `v` they form a
clique, and there are fewer of them than the clique number. The degeneracy colouring
`SimpleGraph.colorable_succ_of_forall_exists_card_le` then gives the colouring. This is the
colouring from the last vertex of `σ` to the first.

Every subgraph of a chordal graph induced on a finite set of vertices is chordal and finite, so it
has a perfect elimination ordering by the theorem of Fulkerson and Gross
(`SimpleGraph.IsChordal.exists_isPerfectEliminationOrder`). Thus every chordal graph is perfect.

## Main results

* `SimpleGraph.IsPerfectEliminationOrder.colorable_cliqueNum`: a graph with a perfect elimination
  ordering can be coloured with as many colours as its clique number.
* `SimpleGraph.IsChordal.isPerfect`: every chordal graph is perfect.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Proposition 5.5.2.
* L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization 1 (4), 2014, Sections 5.2 and 5.3.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A graph with a perfect elimination ordering can be coloured with as many colours as its clique
number. -/
theorem IsPerfectEliminationOrder.colorable_cliqueNum {n : ℕ} {σ : V ≃ Fin n}
    (hσ : G.IsPerfectEliminationOrder σ) : G.Colorable G.cliqueNum := by
  classical
  have : Finite V := .of_equiv _ σ.symm
  cases isEmpty_or_nonempty V
  · exact .of_isEmpty _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero G.cliqueNum_ne_zero_of_finite
  rw [hk]
  refine colorable_succ_of_forall_exists_card_le fun s hs ↦ ?_
  -- the vertex of `s` that comes first in `σ`: its neighbours in `s` come after it
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image σ hs
  have hc : G.IsClique (insert v {w ∈ s | G.Adj v w} : Finset V) := by
    rw [coe_insert]
    refine (hσ.isClique_insert v).subset (Set.insert_subset_insert fun w hw ↦ ?_)
    obtain ⟨hws, hvw⟩ := mem_filter.1 (mem_coe.1 hw)
    exact ⟨hvw, (hmin w hws).lt_of_ne (σ.injective.ne (G.ne_of_adj hvw))⟩
  have := hc.card_le_cliqueNum
  rw [card_insert_of_notMem (by simp), hk] at this
  exact ⟨v, hv, Nat.le_of_succ_le_succ this⟩

/-- **Chordal graphs are perfect.** -/
theorem IsChordal.isPerfect (hG : G.IsChordal) : G.IsPerfect :=
  isPerfect_iff_forall_colorable.2 fun s ↦
    let ⟨_, _, hσ⟩ := (hG.induce (s : Set V)).exists_isPerfectEliminationOrder
    hσ.colorable_cliqueNum

end SimpleGraph
