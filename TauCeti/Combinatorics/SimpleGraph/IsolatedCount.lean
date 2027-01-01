/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import TauCeti.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The number of isolated vertices of a finite graph

`SimpleGraph.isolatedCount G` is the number of isolated vertices of a finite graph `G`, the
vertices adjacent to no vertex (Mathlib's `SimpleGraph.IsIsolated`). It is the count whose law
under the binomial random graph is approximated by normal and Poisson laws.

Erasing the edges at a vertex `v` (Mathlib's `SimpleGraph.deleteIncidenceSet`) makes `v` isolated
and isolates the vertices whose only neighbour is `v`, so it adds them to the count. This is the
operation of the size-bias coupling of the count. Pulling a graph back along a bijection of the
vertices permutes its isolated vertices, so it preserves the count.

## Main results

* `SimpleGraph.isolatedCount_eq_card_filter_isIsolated`: the count is the number of vertices
  satisfying `SimpleGraph.IsIsolated`, for any decidability instance;
* `SimpleGraph.isolatedCount_eq_sum_indicator`: the count is the sum over the vertices of the
  indicator that the vertex is isolated;
* `SimpleGraph.isolatedCount_eq_zero_iff`, `SimpleGraph.isolatedCount_bot`,
  `SimpleGraph.isolatedCount_top`: the count vanishes exactly when no vertex is isolated, every
  vertex of the empty graph is isolated, and no vertex of the complete graph on at least two
  vertices is;
* `SimpleGraph.isolatedCount_antitone`, `SimpleGraph.monotone_isolatedCount_eq_zero`: adding edges
  does not increase the count, so the absence of isolated vertices is an increasing property;
* `SimpleGraph.isolatedCount_add_one_ne_card`: a graph never has all vertices but one isolated;
* `SimpleGraph.isolatedCount_deleteIncidenceSet_add_indicator`: erasing the edges at `v` adds `v`
  and the vertices whose only neighbour is `v` to the isolated vertices;
* `SimpleGraph.isolatedCount_comap_equiv`: pulling back along a bijection preserves the count.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [Fintype V]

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

/-- A finite graph has no isolated vertex exactly when its number of isolated vertices is zero. -/
theorem isolatedCount_eq_zero_iff {G : SimpleGraph V} :
    G.isolatedCount = 0 ↔ ∀ v, ¬ G.IsIsolated v := by
  classical
  simp [isolatedCount_eq_card_filter_isIsolated, filter_eq_empty_iff]

/-- Every vertex of the empty graph is isolated. -/
@[simp]
theorem isolatedCount_bot : (⊥ : SimpleGraph V).isolatedCount = Fintype.card V := by
  classical
  simp [isolatedCount_eq_card_filter_isIsolated]

/-- Adding edges does not increase the number of isolated vertices. -/
theorem isolatedCount_antitone : Antitone (isolatedCount : SimpleGraph V → ℕ) := by
  classical
  intro G H hGH
  simp only [isolatedCount_eq_card_filter_isIsolated]
  exact card_le_card <| monotone_filter_right _ fun _ _ hv w hw ↦ hv w (hGH hw)

/-- The absence of isolated vertices is an increasing property: adding edges preserves it. -/
theorem monotone_isolatedCount_eq_zero :
    Monotone fun G : SimpleGraph V ↦ G.isolatedCount = 0 :=
  fun _ _ h hG ↦ Nat.le_zero.1 ((isolatedCount_antitone h).trans_eq hG)

/-- A graph never has all vertices but one isolated: the ends of an edge are two vertices that are
not isolated. -/
theorem isolatedCount_add_one_ne_card (G : SimpleGraph V) :
    G.isolatedCount + 1 ≠ Fintype.card V := by
  classical
  intro h
  rw [isolatedCount_eq_card_filter_isIsolated, ← card_univ (α := V),
    ← card_filter_add_card_filter_not (s := univ) G.IsIsolated, add_right_inj, eq_comm,
    card_eq_one] at h
  obtain ⟨v, hv⟩ := h
  -- `v` is the only vertex that is not isolated, but its neighbours are not isolated either
  have hmem (w : V) : ¬ G.IsIsolated w ↔ w = v := by simpa using Finset.ext_iff.1 hv w
  obtain ⟨w, hvw⟩ := exists_adj_iff_not_isIsolated.2 ((hmem v).2 rfl)
  exact hvw.ne' ((hmem w).1 hvw.not_isIsolated_right)

/-- The complete graph on at least two vertices has no isolated vertex. -/
@[simp]
theorem isolatedCount_top [Nontrivial V] : (⊤ : SimpleGraph V).isolatedCount = 0 :=
  isolatedCount_eq_zero_iff.2
    (support_eq_univ_iff_forall_not_isIsolated.1 support_top_of_nontrivial)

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
  exact Fintype.card_congr (e.subtypeEquiv fun v ↦ isIsolated_comap_iff G e.surjective)

end SimpleGraph
