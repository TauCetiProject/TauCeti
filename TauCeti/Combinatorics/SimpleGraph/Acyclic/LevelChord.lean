/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Enumerative.DyckWord.Height
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Level chords of walks in forests

Let `v 0, …, v d` be a walk in a simple graph, and consider the distances of its vertices from
`v 0`. If the graph is bipartite, they are the heights of a prefix of a Dyck word
(`TauCeti.IsDyckHeight`). If it is a forest, the walk is at the same vertex at both ends of a level
chord of this function (`TauCeti.IsLevelChord`), that is, when it comes back to the same distance
without getting closer to `v 0` in between.

## Main results

* `SimpleGraph.Colorable.isDyckHeight_dist`: the distances along a walk in a bipartite graph.
* `SimpleGraph.IsAcyclic.eq_of_isLevelChord_dist`: the level chords of a walk in a forest.
-/

public section

namespace SimpleGraph

open TauCeti

variable {V : Type*} {G : SimpleGraph V} {v : ℕ → V} {d i j : ℕ}

/-- The distances from the first vertex along a walk of `d` steps in a bipartite graph are the
heights of a prefix of a Dyck word. -/
theorem Colorable.isDyckHeight_dist (hG : G.Colorable 2)
    (hv : ∀ k < d, G.Adj (v k) (v (k + 1))) : IsDyckHeight (fun k ↦ G.dist (v 0) (v k)) d := by
  refine ⟨dist_self, fun k hk ↦ ?_⟩
  have hr : G.Reachable (v 0) (v k) := by
    clear * - hv hk
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hv k (by omega)).reachable
  have := hG.dist_eq_dist_add_one_of_adj_of_reachable (v 0) (hv k hk) hr
  omega

/-- **Level chords of a walk in a forest.** If a walk of `d` steps in a forest comes back to the
same distance from its first vertex without getting closer to it in between, it comes back to the
same vertex. -/
theorem IsAcyclic.eq_of_isLevelChord_dist (hG : G.IsAcyclic) (hv : ∀ k < d, G.Adj (v k) (v (k + 1)))
    (hij : IsLevelChord (fun k ↦ G.dist (v 0) (v k)) i j) (hj : j ≤ d) : v i = v j := by
  have hh := hG.isBipartite.isDyckHeight_dist hv
  induction j using Nat.strong_induction_on generalizing i with | _ j ih =>
  obtain rfl | hlt := hij.le.eq_or_lt
  · rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
  -- The last step goes closer to the first vertex, and the step to `m + 1` which matches it goes
  -- away from it. Both are steps between `v j` and its only neighbour closer to the first vertex.
  have hd := (hh.step j hj).resolve_left fun hd ↦ hlt.ne (hij.eq_of_up (Nat.lt_of_succ_le hd.ge))
  obtain ⟨m, hm, hm₁, hm₂⟩ := exists_isLevelChord_of_down
    (h := fun k ↦ G.dist (v 0) (v k)) (Nat.le_of_lt_succ hlt) hij.eq.le
    (fun k hk ↦ by have := hh.step k (hk.2.trans hj); omega) hd
  have hmj : v (m + 1) = v j := ih j j.lt_succ_self hm₂ (by omega)
  have hadj : G.Adj (v j) (v m) := hmj ▸ (hv m (hm.2.trans hj)).symm
  have hr : G.Reachable (v 0) (v j) := Reachable.of_dist_ne_zero (by omega)
  have hne : v j ≠ v 0 := fun h ↦ by simp [h] at hd
  have hm' := hm₁.eq
  exact (ih m (by have := hm.2; omega) (hij.of_trans_right hm₁ hm.1) (by have := hm.2; omega)).trans
    ((hG.existsUnique_adj_dist_lt hr hne).unique ⟨hadj, by omega⟩ ⟨hv j hj, by omega⟩)

end SimpleGraph
