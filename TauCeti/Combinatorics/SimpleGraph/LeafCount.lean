/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.IsolatedCount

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

* `SimpleGraph.leafCount_eq_card_filter_degree_eq_one`,
  `SimpleGraph.leafNeighborCount_eq_card_filter_adj_and_degree_eq_one`: the counts in terms of
  degrees, through `SimpleGraph.exists_neighborSet_eq_singleton_iff_degree_eq_one` and
  `SimpleGraph.neighborSet_eq_singleton_iff_adj_and_degree_eq_one`;
* `SimpleGraph.sum_leafNeighborCount`: the counts by attachment vertex sum to `leafCount`;
* `SimpleGraph.leafNeighborCount_eq_sum_indicator`: `leafNeighborCount G v` as a sum of
  indicators;
* `SimpleGraph.IsIsolated.leafNeighborCount_eq_zero`: no vertex is attached to an isolated vertex;
* `SimpleGraph.isolatedCount_deleteIncidenceSet_sub`: the number of isolated vertices gained by
  erasing the edges at `v`;
* `SimpleGraph.sum_isolatedCount_deleteIncidenceSet_sub`: the sum of these gains over all `v`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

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

/-- An isolated vertex is not the only neighbour of any vertex. -/
theorem IsIsolated.leafNeighborCount_eq_zero {G : SimpleGraph V} {v : V} (h : G.IsIsolated v) :
    G.leafNeighborCount v = 0 := by
  classical
  simp [leafNeighborCount, h.neighborSet_ne_singleton]

/-- **Erasing the edges at a vertex.** Erasing the edges at `v` adds to the number of isolated
vertices the number of neighbours of `v` of degree one, and one more if `v` is not isolated. -/
theorem isolatedCount_deleteIncidenceSet_sub (v : V) {R : Type*} [AddCommGroupWithOne R] :
    ((G.deleteIncidenceSet v).isolatedCount : R) - G.isolatedCount =
      G.leafNeighborCount v + 1 - {H : SimpleGraph V | H.IsIsolated v}.indicator 1 G := by
  rw [sub_eq_sub_iff_add_eq_add, isolatedCount_deleteIncidenceSet_add_indicator,
    leafNeighborCount_eq_sum_indicator]
  ac_rfl

/-- Every vertex of degree one is attached to exactly one vertex, so the numbers of vertices of
degree one attached to the vertices `v` sum to the number of vertices of degree one. -/
@[simp]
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

/-- Summed over the vertex `v`, the numbers of isolated vertices gained by erasing the edges at `v`
add up to `n + (Y - X)`, where `n` is the number of vertices, `X` that of isolated vertices and `Y`
that of vertices of degree one. -/
theorem sum_isolatedCount_deleteIncidenceSet_sub {R : Type*} [AddCommGroupWithOne R] :
    ∑ v, (((G.deleteIncidenceSet v).isolatedCount : R) - G.isolatedCount) =
      Fintype.card V + ((G.leafCount : R) - G.isolatedCount) := by
  simp_rw [isolatedCount_deleteIncidenceSet_sub]
  rw [sum_sub_distrib, sum_add_distrib, ← isolatedCount_eq_sum_indicator, ← Nat.cast_sum,
    sum_leafNeighborCount, sum_const, card_univ, nsmul_one, add_comm (G.leafCount : R),
    add_sub_assoc]

end SimpleGraph
