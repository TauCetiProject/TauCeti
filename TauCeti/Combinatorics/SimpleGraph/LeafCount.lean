/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Counting the vertices of degree one

A vertex `u` of a graph has degree one exactly when its neighbour set is a singleton `{v}`; it is
then attached to the single vertex `v`. This file counts these vertices in a finite graph, in total
and by the vertex they are attached to:

* `SimpleGraph.leafCount G`: the number of vertices of degree one;
* `SimpleGraph.leafNeighborCount G v`: the number of vertices whose only neighbour is `v`, that
  is, the number of neighbours of `v` of degree one.

Every vertex of degree one is attached to exactly one vertex, so the counts by attachment vertex
sum to the total count (`SimpleGraph.sum_leafNeighborCount`). With it, both counts are sums of
indicators of the events `{H | H.neighborSet u = {v}}`, the form in which their moments under a
random graph model are computed.

These counts enter the normal approximation of the number of isolated vertices of a binomial
random graph by a size-bias coupling: erasing the edges at a vertex `v` isolates `v` together with
the `leafNeighborCount G v` neighbours of `v` of degree one (Ross, *Fundamentals of Stein's
method*, Example 3.9 and Theorem 3.17).

## Main definitions

* `SimpleGraph.leafCount`, `SimpleGraph.leafNeighborCount`.

## Main results

* `SimpleGraph.exists_neighborSet_eq_singleton_iff_degree_eq_one`,
  `SimpleGraph.neighborSet_eq_singleton_iff_adj_and_degree_eq_one`: the neighbour set is a
  singleton exactly when the degree is one;
* `SimpleGraph.leafCount_eq_card_filter_degree_eq_one`,
  `SimpleGraph.leafNeighborCount_eq_card_filter_adj_and_degree_eq_one`: the counts in terms of
  degrees;
* `SimpleGraph.sum_leafNeighborCount`: the counts by attachment vertex sum to `leafCount`;
* `SimpleGraph.leafNeighborCount_eq_sum_indicator`: `leafNeighborCount G v` as a sum of
  indicators.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

section Degree

variable {G : SimpleGraph V}

/-- The neighbour set of `u` is a singleton exactly when `u` has degree one. -/
theorem exists_neighborSet_eq_singleton_iff_degree_eq_one {u : V} [Fintype (G.neighborSet u)] :
    (∃ w, G.neighborSet u = {w}) ↔ G.degree u = 1 := by
  simp only [degree_eq_one_iff_existsUnique_adj, Set.ext_iff, mem_neighborSet,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (hw w).2 rfl, fun y hy => (hw y).1 hy⟩
  · rintro ⟨w, hw, huniq⟩
    exact ⟨w, fun y => ⟨huniq y, fun h => h ▸ hw⟩⟩

/-- The only neighbour of `u` is `v` exactly when `u` is adjacent to `v` and has degree one. -/
theorem neighborSet_eq_singleton_iff_adj_and_degree_eq_one {u v : V}
    [Fintype (G.neighborSet u)] : G.neighborSet u = {v} ↔ G.Adj u v ∧ G.degree u = 1 := by
  rw [← exists_neighborSet_eq_singleton_iff_degree_eq_one]
  constructor
  · intro h
    exact ⟨(G.mem_neighborSet u v).1 (h ▸ Set.mem_singleton v), v, h⟩
  · rintro ⟨huv, w, hw⟩
    have hvw : v = w := by
      simpa [hw] using (G.mem_neighborSet u v).2 huv
    rw [hw, hvw]

end Degree

variable [Fintype V] (G : SimpleGraph V)

/-- The number of vertices of degree one of a finite graph: the vertices whose neighbour set is a
singleton. -/
noncomputable def leafCount : ℕ := by
  classical
  exact #{u | ∃ w, G.neighborSet u = {w}}

/-- The number of vertices of a finite graph whose only neighbour is `v`: the neighbours of `v` of
degree one. -/
noncomputable def leafNeighborCount (v : V) : ℕ := by
  classical
  exact #{u | G.neighborSet u = {v}}

/-- `leafCount` counts the vertices of degree one. -/
theorem leafCount_eq_card_filter_degree_eq_one [DecidableRel G.Adj] :
    G.leafCount = #{u | G.degree u = 1} := by
  classical
  rw [leafCount]
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  exact exists_neighborSet_eq_singleton_iff_degree_eq_one

/-- `leafNeighborCount G v` counts the neighbours of `v` of degree one. -/
theorem leafNeighborCount_eq_card_filter_adj_and_degree_eq_one [DecidableRel G.Adj] (v : V) :
    G.leafNeighborCount v = #{u | G.Adj u v ∧ G.degree u = 1} := by
  classical
  rw [leafNeighborCount]
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  exact neighborSet_eq_singleton_iff_adj_and_degree_eq_one

/-- `leafNeighborCount G v` is the sum over the vertices `u` of the indicator that the only
neighbour of `u` is `v`. -/
theorem leafNeighborCount_eq_sum_indicator (v : V) {R : Type*} [AddCommMonoidWithOne R] :
    (G.leafNeighborCount v : R) =
      ∑ u, {H : SimpleGraph V | H.neighborSet u = {v}}.indicator 1 G := by
  classical
  rw [leafNeighborCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : G.neighborSet u = {v} <;> simp [h]

/-- Every vertex of degree one is attached to exactly one vertex, so the numbers of vertices of
degree one attached to the vertices `v` sum to the number of vertices of degree one. -/
theorem sum_leafNeighborCount : ∑ v, G.leafNeighborCount v = G.leafCount := by
  classical
  have h (u : V) : (∑ v, if G.neighborSet u = {v} then 1 else 0) =
      if ∃ w, G.neighborSet u = {w} then 1 else 0 := by
    by_cases hu : ∃ w, G.neighborSet u = {w}
    · obtain ⟨w, hw⟩ := hu
      simp [hw]
    · simp only [hu, ite_false]
      exact sum_eq_zero fun v _ => by simpa using fun hv => hu ⟨v, hv⟩
  simp only [leafNeighborCount, leafCount, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => h u

end SimpleGraph
