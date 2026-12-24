/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The number of isolated vertices of a finite graph

`SimpleGraph.isolatedCount G` is the number of isolated vertices of a finite graph `G`, the
vertices adjacent to no vertex (Mathlib's `SimpleGraph.IsIsolated`). It is the count whose law
under the binomial random graph is approximated by normal and Poisson laws.

Erasing the edges at a vertex `v` (Mathlib's `SimpleGraph.deleteIncidenceSet`) makes `v` isolated,
isolates the vertices whose only neighbour is `v`, and changes nothing when `v` is already
isolated. This is the operation of the size-bias coupling
of the count. Pulling a graph back along a bijection of the vertices permutes its isolated
vertices, so it preserves the count.

## Main results

* `SimpleGraph.isolatedCount_eq_card_filter_isIsolated`: the count is the number of vertices
  satisfying `SimpleGraph.IsIsolated`, for any decidability instance;
* `SimpleGraph.isolatedCount_eq_sum_indicator`: the count is the sum over the vertices of the
  indicator that the vertex is isolated;
* `SimpleGraph.IsIsolated.deleteIncidenceSet_eq`: erasing the edges at an isolated vertex changes
  nothing;
* `SimpleGraph.isolatedCount_deleteIncidenceSet_add_indicator`: erasing the edges at `v` adds `v`
  and the vertices whose only neighbour is `v` to the isolated vertices;
* `SimpleGraph.isolatedCount_comap_equiv`: pulling back along a bijection preserves the count.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*}

section IsIsolated

/-- Erasing the edges at `v` makes `v` isolated. -/
@[simp]
theorem isIsolated_deleteIncidenceSet_self (G : SimpleGraph V) (v : V) :
    (G.deleteIncidenceSet v).IsIsolated v :=
  fun _ h ↦ (deleteIncidenceSet_adj.1 h).2.1 rfl

/-- Erasing the edges at an isolated vertex changes nothing. -/
theorem IsIsolated.deleteIncidenceSet_eq {G : SimpleGraph V} {v : V} (h : G.IsIsolated v) :
    G.deleteIncidenceSet v = G := by
  ext a b
  rw [deleteIncidenceSet_adj]
  refine ⟨fun hab ↦ hab.1, fun hab ↦ ⟨hab, ?_, ?_⟩⟩
  · rintro rfl
    exact h b hab
  · rintro rfl
    exact h a hab.symm

/-- After erasing the edges at `v`, a vertex `w ≠ v` is isolated exactly when it was isolated or
its only neighbour was `v`. -/
theorem isIsolated_deleteIncidenceSet_iff {G : SimpleGraph V} {v w : V} (hw : w ≠ v) :
    (G.deleteIncidenceSet v).IsIsolated w ↔ G.IsIsolated w ∨ G.neighborSet w = {v} := by
  simp only [IsIsolated, deleteIncidenceSet_adj, Set.ext_iff, mem_neighborSet,
    Set.mem_singleton_iff, not_and]
  constructor
  · intro h
    by_cases hwv : G.Adj w v
    · exact .inr fun u ↦ ⟨fun hu ↦ by_contra fun huv ↦ h u hu hw huv, fun huv ↦ huv ▸ hwv⟩
    · exact .inl fun u hu ↦ h u hu hw fun huv ↦ hwv (huv ▸ hu)
  · rintro (h | h) u hu - huv
    · exact h u hu
    · exact huv ((h u).1 hu)

/-- No vertex has an isolated vertex as its only neighbour. -/
theorem IsIsolated.neighborSet_ne_singleton {G : SimpleGraph V} {v : V} (h : G.IsIsolated v)
    (w : V) : G.neighborSet w ≠ {v} := fun hw ↦
  h w ((G.mem_neighborSet w v).1 (by rw [hw]; exact Set.mem_singleton v)).symm

/-- No vertex is its own only neighbour. -/
theorem neighborSet_ne_singleton_self (G : SimpleGraph V) (v : V) : G.neighborSet v ≠ {v} :=
  fun h ↦ G.notMem_neighborSet_self (h ▸ Set.mem_singleton v)

/-- A vertex of the pullback of `G` along a bijection `e` is isolated exactly when its image is
isolated in `G`. -/
@[simp]
theorem isIsolated_comap_equiv_iff (G : SimpleGraph W) (e : V ≃ W) {v : V} :
    (G.comap e).IsIsolated v ↔ G.IsIsolated (e v) := by
  simp only [IsIsolated, comap_adj]
  exact ⟨fun h w hw ↦ h (e.symm w) (by simpa using hw), fun h w ↦ h (e w)⟩

/-- Erasing the edges at `v` commutes with pulling back along a bijection `e`, which carries `v` to
`e v`. -/
theorem deleteIncidenceSet_comap_equiv (G : SimpleGraph W) (e : V ≃ W) (v : V) :
    (G.comap e).deleteIncidenceSet v = (G.deleteIncidenceSet (e v)).comap e := by
  ext a b
  simp [deleteIncidenceSet_adj, e.injective.ne_iff]

end IsIsolated

variable [Fintype V]

/-- The number of isolated vertices of a finite graph. -/
noncomputable def isolatedCount (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => ∀ y, ¬ G.Adj x y)).card

/-- The number of isolated vertices is the number of vertices satisfying
`SimpleGraph.IsIsolated`, for any decidability instance. -/
theorem isolatedCount_eq_card_filter_isIsolated (G : SimpleGraph V)
    [DecidablePred G.IsIsolated] : G.isolatedCount = #{v | G.IsIsolated v} := by
  rw [isolatedCount]
  -- the definition uses the classical decidability instance
  congr!

/-- The number of isolated vertices is the sum over the vertices of the indicator that the vertex
is isolated. -/
theorem isolatedCount_eq_sum_indicator (G : SimpleGraph V) {R : Type*} [AddCommMonoidWithOne R] :
    (G.isolatedCount : R) = ∑ v, {H : SimpleGraph V | H.IsIsolated v}.indicator 1 G := by
  classical
  rw [isolatedCount_eq_card_filter_isIsolated, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun v _ ↦ by by_cases h : G.IsIsolated v <;> simp [h]

/-- **Erasing the edges at a vertex.** Erasing the edges at `v` makes `v` isolated and isolates the
vertices whose only neighbour is `v`, and it isolates no other vertex:
`W(G.deleteIncidenceSet v) + 1_{v isolated} = W(G) + 1 + #{w | N(w) = {v}}`, where `W` is the
number of isolated vertices. -/
theorem isolatedCount_deleteIncidenceSet_add_indicator (G : SimpleGraph V) (v : V) {R : Type*}
    [AddCommMonoidWithOne R] :
    ((G.deleteIncidenceSet v).isolatedCount : R) +
        {H : SimpleGraph V | H.IsIsolated v}.indicator 1 G =
      G.isolatedCount + 1 + ∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator 1 G := by
  classical
  simp only [isolatedCount_eq_sum_indicator]
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v),
    ← add_sum_erase _ _ (mem_univ v)]
  have hsum : ∑ w ∈ univ.erase v,
        {H : SimpleGraph V | H.IsIsolated w}.indicator (1 : SimpleGraph V → R)
          (G.deleteIncidenceSet v) =
      ∑ w ∈ univ.erase v,
        ({H : SimpleGraph V | H.IsIsolated w}.indicator (1 : SimpleGraph V → R) G +
          {H : SimpleGraph V | H.neighborSet w = {v}}.indicator 1 G) := by
    refine sum_congr rfl fun w hw ↦ ?_
    have hwv := (mem_erase.1 hw).1
    by_cases hiso : G.IsIsolated w
    · simp [hiso, (isIsolated_deleteIncidenceSet_iff hwv).2 (.inl hiso)]
    · by_cases hN : G.neighborSet w = {v}
      · simp [hiso, hN, (isIsolated_deleteIncidenceSet_iff hwv).2 (.inr hN)]
      · simp [hiso, hN, isIsolated_deleteIncidenceSet_iff hwv]
  rw [hsum, sum_add_distrib]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, isIsolated_deleteIncidenceSet_self,
    neighborSet_ne_singleton_self,
    ite_true, ite_false, Pi.one_apply, zero_add]
  ac_rfl

/-- Pulling a graph back along a bijection of the vertices preserves the number of isolated
vertices. -/
@[simp]
theorem isolatedCount_comap_equiv [Fintype W] (G : SimpleGraph W) (e : V ≃ W) :
    (G.comap e).isolatedCount = G.isolatedCount := by
  classical
  simp only [isolatedCount_eq_card_filter_isIsolated, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun v ↦ isIsolated_comap_equiv_iff G e)

end SimpleGraph
