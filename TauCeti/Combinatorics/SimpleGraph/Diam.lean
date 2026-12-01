/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Distances along shortest walks

The penultimate vertex of a shortest walk is one step closer to its start, so a vertex at positive
distance from `x` has a neighbour one step closer to `x`. Every natural number up to the diameter
of a graph on a nonempty type is the distance of some pair of vertices: the vertices of a shortest
walk between two vertices at distance `diam` realise all the smaller distances from its start.
This complements `Mathlib.Combinatorics.SimpleGraph.Diam`, which provides a pair at distance
`diam` (`SimpleGraph.exists_dist_eq_diam`). On a finite vertex type, the neighbours of `y`
split by their distance from `x` into those one step closer, at the same distance and one step
further away.

## Main results

* `SimpleGraph.exists_adj_dist_add_one_eq`, `SimpleGraph.exists_adj_dist_eq`: a vertex at
  positive distance from another has a neighbour one step closer to it.
* `SimpleGraph.exists_dist_eq_of_le_diam`: for `i ≤ G.diam` there are vertices at distance `i`.
* `SimpleGraph.card_adj_dist_add_card_add_card`: the degree of `y` is the number of its
  neighbours at distance `dist x y - 1`, `dist x y` and `dist x y + 1` from `x`.
* `SimpleGraph.card_adj_dist_eq_one`: the neighbours of `y` are the vertices at distance `1`.
* `SimpleGraph.card_adj_dist_add_one_eq_card_sub_one`: on a preconnected graph, the neighbours of
  `y` one step closer to `x` are those at distance `dist x y - 1` from `x`.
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

section Count

open Finset

variable [Fintype V] [DecidableRel G.Adj]

/-- The neighbours of `y` split by their distance from `x` into those one step closer, those at
the same distance and those one step further away. -/
theorem card_adj_dist_add_card_add_card (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} + #{z | G.Adj y z ∧ G.dist x z = G.dist x y} +
      #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} = G.degree y := by
  classical
  rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← card_neighborFinset_eq_degree,
    neighborFinset_eq_filter, ← filter_or, ← filter_or]
  · congr 1
    exact filter_congr fun z _ ↦ ⟨by tauto, fun h ↦ by
      rcases h.diff_dist_adj (u := x) with h' | h' | h' <;> simp only [h, true_and] <;> omega⟩
  · rw [← filter_or, disjoint_filter]
    rintro z - (⟨-, h⟩ | ⟨-, h⟩) ⟨-, h'⟩ <;> omega
  · rw [disjoint_filter]
    rintro z - ⟨-, h⟩ ⟨-, h'⟩
    omega

/-- The neighbours of `y` are exactly the vertices at distance `1` from `y`. -/
theorem card_adj_dist_eq_one (y : V) : #{z | G.Adj y z ∧ G.dist y z = 1} = G.degree y := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact congrArg card (filter_congr fun z _ ↦ by simp [dist_eq_one_iff_adj])

/-- On a preconnected graph, the neighbours of `y` one step closer to `x` are those at distance
`dist x y - 1` from `x`; for `x = y` both sets are empty. -/
theorem card_adj_dist_add_one_eq_card_sub_one (hG : G.Preconnected) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} =
      #{z | G.Adj y z ∧ G.dist x z = G.dist x y - 1} := by
  refine congrArg card (filter_congr fun z _ ↦ and_congr_right fun hyz ↦ ⟨by omega, fun h ↦ ?_⟩)
  obtain hxy | hxy := eq_or_ne (G.dist x y) 0
  · rw [hxy, Nat.zero_sub, (hG x z).dist_eq_zero_iff] at h
    rw [(hG x y).dist_eq_zero_iff] at hxy
    exact absurd (hxy ▸ h) hyz.ne
  · omega

end Count

end SimpleGraph
