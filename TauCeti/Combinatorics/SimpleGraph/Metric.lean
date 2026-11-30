/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Graph metric

This file collects general facts about graph distance `SimpleGraph.dist` and shortest walks,
complementing `Mathlib.Combinatorics.SimpleGraph.Metric`.

## Main results

* `SimpleGraph.exists_adj_dist_eq_sub_one`: a vertex at positive distance from `y` has a neighbour
  one step closer to `y`.
* `SimpleGraph.Walk.notMem_support_of_length_lt_dist`: a walk from `u` shorter than `G.dist u w`
  cannot visit `w`.
* `SimpleGraph.dist_eq_two_iff`: characterization of distance `2` via distinctness, non-adjacency,
  and having a common neighbour.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `0 < G.dist u y`, then `u` has a neighbour at distance `G.dist u y - 1` from `y`. -/
theorem exists_adj_dist_eq_sub_one {u y : V} (hpos : 0 < G.dist u y) :
    ∃ z, G.Adj u z ∧ G.dist z y = G.dist u y - 1 := by
  obtain ⟨p, _, hplen⟩ := (Reachable.of_dist_ne_zero hpos.ne').exists_path_of_dist
  have hp_pos : 0 < p.length := hplen ▸ hpos
  cases hp : p with
  | nil => simp [hp] at hp_pos
  | @cons _ z _ huz p' =>
    have hsub : p'.IsSubwalk (Walk.cons huz p') := Walk.isSubwalk_cons p' huz
    have hplen' : (Walk.cons huz p').length = G.dist u y := hp ▸ hplen
    have htail := length_eq_dist_of_subwalk hplen' hsub
    simp only [Walk.length_cons] at hplen'
    exact ⟨z, huz, by omega⟩

/-- A vertex whose distance from the start of a walk exceeds the walk's length does not lie on the
walk. -/
theorem Walk.notMem_support_of_length_lt_dist {u v w : V} (p : G.Walk u v)
    (hlt : p.length < G.dist u w) : w ∉ p.support := by
  classical
  intro hw
  have hle := Walk.length_takeUntil_le_length p hw
  have hdist : G.dist u w ≤ (p.takeUntil w hw).length := SimpleGraph.dist_le _
  omega

/-- Two vertices in a graph are at distance `2` iff they are distinct, non-adjacent, and have a
common neighbour. -/
theorem dist_eq_two_iff {u v : V} :
    G.dist u v = 2 ↔ u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : G.Reachable u v := Reachable.of_dist_ne_zero (by omega)
    refine edist_eq_two_iff.mp ?_
    rw [← hr.coe_dist_eq_edist, h]
    norm_cast
  · obtain ⟨w, hw⟩ := h.2.2
    rw [mem_commonNeighbors] at hw
    have hr : G.Reachable u v := hw.1.reachable.trans hw.2.symm.reachable
    have hed : G.edist u v = 2 := edist_eq_two_iff.mpr h
    have hcoe : (G.dist u v : ℕ∞) = 2 := hr.coe_dist_eq_edist.trans hed
    exact_mod_cast hcoe

end SimpleGraph
