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
A vertex is processed exactly when it was current at an earlier step. Thus the current
sets at distinct steps are disjoint.
-/

public section

open Finset TauCeti

variable {V : Type*} [Fintype V] [LinearOrder V]

namespace TauCeti.ExplorationState

/-- Two successive states determine the discoveries without querying adjacency again. -/
theorem step_waiting_inter_unseen (s : ExplorationState V) (G : SimpleGraph V) :
    (s.step G).waiting ∩ s.unseen = s.discoveries G := by
  ext v
  simp only [step_waiting, mem_inter, mem_union, mem_sdiff, mem_discoveries, mem_unseen]
  grind

end TauCeti.ExplorationState

namespace SimpleGraph

variable (G : SimpleGraph V) {k : ℕ}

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

end SimpleGraph
