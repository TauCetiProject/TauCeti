/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Every distance up to the diameter occurs

Every natural number up to the diameter of a graph on a nonempty type is the distance of some pair
of vertices: the vertices of a shortest walk between two vertices at distance `diam` realise all
the smaller distances from its start. This complements `Mathlib.Combinatorics.SimpleGraph.Diam`,
which provides a pair at distance `diam` (`SimpleGraph.exists_dist_eq_diam`).

## Main results

* `SimpleGraph.exists_dist_eq_of_le_diam`: for `i ≤ G.diam` there are vertices at distance `i`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every distance up to the diameter occurs: for `i ≤ G.diam` there are two vertices at distance
`i`. -/
theorem exists_dist_eq_of_le_diam [Nonempty V] {i : ℕ} (hi : i ≤ G.diam) :
    ∃ u v, G.dist u v = i := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain hd | hd := eq_or_ne G.diam 0
  · exact ⟨u, u, by rw [dist_self]; omega⟩
  obtain ⟨p, hp⟩ := (Reachable.of_dist_ne_zero (huv ▸ hd)).exists_walk_length_eq_dist
  refine ⟨u, p.getVert i, le_antisymm ?_ ?_⟩
  · exact (G.dist_le (p.take i)).trans (Walk.take_length p i ▸ inf_le_left)
  · have hdrop := G.dist_le (p.drop i)
    have htri := (p.take i).reachable.dist_triangle_left v
    rw [Walk.drop_length] at hdrop
    omega

end SimpleGraph
