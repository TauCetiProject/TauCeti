/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Exploration.Basic

/-!
# Recovering discoveries and processing times in graph exploration

Intersecting the next waiting set with the current unseen set recovers the discoveries.
The current sets at distinct times are disjoint and partition the vertices. The formulas
for the processed count and the edgeless walk include times after exploration stops.
-/

public section

open Finset TauCeti

variable {V : Type*} [Fintype V] [LinearOrder V]

namespace TauCeti.ExplorationState

variable {s : ExplorationState V}

/-- In a disjoint state there is no current vertex exactly when all vertices are processed. -/
theorem current_eq_empty_iff_processed_eq_univ (h : Disjoint s.processed s.waiting) :
    s.current = ∅ ↔ s.processed = univ := by
  refine ⟨fun hc ↦ ?_, current_eq_empty_of_processed_eq_univ h⟩
  by_contra hp
  have := card_current_eq_one ((card_lt_iff_ne_univ _).mpr hp)
  simp [hc] at this

/-- Two successive states determine the discoveries without querying adjacency again. -/
theorem step_waiting_inter_unseen (s : ExplorationState V) (G : SimpleGraph V) :
    (s.step G).waiting ∩ s.unseen = s.discoveries G := by
  ext v
  simp only [step_waiting, mem_inter, mem_union, mem_sdiff, mem_discoveries, mem_unseen]
  grind

end TauCeti.ExplorationState

namespace SimpleGraph

variable (G : SimpleGraph V) {k : ℕ}

/-- The processed count increases by one at each step until it reaches the graph size. -/
@[simp]
theorem card_processed_explorationState_eq_min (k : ℕ) :
    #(G.explorationState k).processed = min k (Fintype.card V) := by
  rcases le_total k (Fintype.card V) with hk | hk
  · rw [G.card_processed_explorationState hk, min_eq_left hk]
  · rw [G.processed_explorationState_of_le hk, card_univ, min_eq_right hk]

/-- All vertices have been processed exactly from the terminal time onwards. -/
@[simp]
theorem processed_explorationState_eq_univ_iff :
    (G.explorationState k).processed = univ ↔ Fintype.card V ≤ k := by
  rw [← card_eq_iff_eq_univ, card_processed_explorationState_eq_min, min_eq_right_iff]

/-- A vertex is processed precisely when it was current at an earlier step. -/
theorem mem_processed_explorationState_iff {v : V} :
    v ∈ (G.explorationState k).processed ↔ ∃ i < k, v ∈ (G.explorationState i).current := by
  rw [processed_explorationState, mem_biUnion]
  simp only [mem_range]

/-- Current sets at distinct times are disjoint, including after completion. -/
theorem pairwise_disjoint_current_explorationState :
    Pairwise fun i j ↦ Disjoint (G.explorationState i).current (G.explorationState j).current := by
  refine Pairwise.of_lt ?_
  intro i j hij
  exact (G.disjoint_current_processed_explorationState j).symm.mono_left fun _ hv ↦
    G.mem_processed_explorationState_iff.mpr ⟨i, hij, hv⟩

/-- Every vertex belongs to exactly one current set. -/
theorem existsUnique_mem_current_explorationState (v : V) :
    ∃! k, v ∈ (G.explorationState k).current := by
  obtain ⟨k, _, hk⟩ := (G.mem_processed_explorationState_iff (k := Fintype.card V) (v := v)).mp
    (by rw [G.processed_explorationState_of_le le_rfl]; exact mem_univ v)
  exact ⟨k, hk, fun j hj ↦ by
    by_contra h
    exact Finset.disjoint_left.mp (G.pairwise_disjoint_current_explorationState h) hj hk⟩

/-- The terminal walk value is strictly below every earlier value. -/
theorem explorationWalk_card_lt (hk : k < Fintype.card V) :
    G.explorationWalk (Fintype.card V) < G.explorationWalk k := by
  rcases G.isExplorationBoundary_iff.mp G.isExplorationBoundary_card with h | h
  · omega
  · exact h k hk

/-- The edgeless walk decreases at every step and stays constant after completion. -/
@[simp]
theorem explorationWalk_bot_eq_neg_min (k : ℕ) :
    (⊥ : SimpleGraph V).explorationWalk k = -↑(min k (Fintype.card V)) := by
  rcases le_total k (Fintype.card V) with hk | hk
  · rw [explorationWalk_bot hk, min_eq_left hk]
  · rw [explorationWalk_of_le _ hk, explorationWalk_bot le_rfl, min_eq_right hk]

end SimpleGraph
