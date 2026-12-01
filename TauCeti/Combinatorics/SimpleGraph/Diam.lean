/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Distances along shortest walks

The penultimate vertex of a shortest walk is one step closer to its start, so a vertex at positive
distance from `x` has a neighbour one step closer to `x`. Every natural number up to the diameter
of a graph on a nonempty type is the distance of some pair of vertices: the vertices of a shortest
walk between two vertices at distance `diam` realise all the smaller distances from its start.
This complements `Mathlib.Combinatorics.SimpleGraph.Diam`, which provides a pair at distance
`diam` (`SimpleGraph.exists_dist_eq_diam`).

## Main results

* `SimpleGraph.exists_adj_dist_add_one_eq`, `SimpleGraph.exists_adj_dist_eq`: a vertex at
  positive distance from another has a neighbour one step closer to it.
* `SimpleGraph.exists_dist_eq_of_le_diam`: for `i ≤ G.diam` there are vertices at distance `i`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex at positive distance from `x` has a neighbour one step closer to `x`. -/
theorem exists_adj_dist_add_one_eq {x v : V} (h : G.dist x v ≠ 0) :
    ∃ u, G.Adj u v ∧ G.dist x u + 1 = G.dist x v := by
  obtain ⟨p, hp⟩ := (Reachable.of_dist_ne_zero h).exists_walk_length_eq_dist
  have hnil : ¬p.Nil := fun hn ↦ h (by rw [← hp, hn.length_eq_zero])
  have hadj := p.adj_penultimate hnil
  refine ⟨p.penultimate, hadj, ?_⟩
  have h1 := G.dist_le p.dropLast
  have h2 := hadj.reachable.dist_triangle_right x
  rw [Walk.length_dropLast] at h1
  rw [dist_eq_one_iff_adj.mpr hadj] at h2
  omega

/-- For `x`, `y` at distance `i + 1`, `x` has a neighbour `u` at distance `i` from `y`. -/
theorem exists_adj_dist_eq {x y : V} {i : ℕ} (h : G.dist x y = i + 1) :
    ∃ u, G.Adj x u ∧ G.dist u y = i := by
  obtain ⟨u, hu, hyu⟩ := exists_adj_dist_add_one_eq (G := G) (x := y) (v := x)
    (by rw [dist_comm]; omega)
  have h1 := dist_comm (G := G) (u := y) (v := x)
  have h2 := dist_comm (G := G) (u := y) (v := u)
  exact ⟨u, hu.symm, by omega⟩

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
