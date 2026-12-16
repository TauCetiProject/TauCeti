/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Dist

import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Every distance up to the diameter occurs

Every natural number up to the diameter of a graph on a nonempty type is the distance of some pair
of vertices: the vertices of a shortest walk between two vertices at distance `diam` realise all
the smaller distances from its start. This complements `Mathlib.Combinatorics.SimpleGraph.Diam`,
which provides a pair at distance `diam` (`SimpleGraph.exists_dist_eq_diam`). The file also
records that a graph of nonzero diameter is connected.

Spacing vertices evenly along such a shortest walk gives, for `r * m ≤ G.diam`, a family of
`m + 1` vertices whose pairwise distances are `r` times the distances between their indices.

## Main results

* `SimpleGraph.exists_dist_eq_of_le_diam`: for `i ≤ G.diam` there are vertices at distance `i`.
* `SimpleGraph.exists_dist_eq_mul_of_mul_le_diam`: for `r * m ≤ G.diam` there are `m + 1`
  vertices `c i` with `G.dist (c i) (c j) = r * Nat.dist i j`.
* `SimpleGraph.dist_eq_two_of_diam_eq_two`: in a graph of diameter `2`, distinct nonadjacent
  vertices are at distance `2`.
* `SimpleGraph.connected_of_diam_ne_zero`: a graph of nonzero diameter is connected.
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

/-- If `r * m ≤ G.diam` in a graph on a nonempty type, there is an indexed family of `m + 1`
vertices `c i` with `G.dist (c i) (c j) = r * Nat.dist i j` for all `i` and `j`. The formula holds
also when `r = 0` or `m = 0`. -/
theorem exists_dist_eq_mul_of_mul_le_diam [Nonempty V] {r m : ℕ} (h : r * m ≤ G.diam) :
    ∃ c : Fin (m + 1) → V, ∀ i j, G.dist (c i) (c j) = r * Nat.dist i.val j.val := by
  obtain ⟨a, b, p, hp, hshort⟩ : ∃ (a b : V) (p : G.Walk a b),
      p.length = G.diam ∧ p.length = G.dist a b := by
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    by_cases hd : G.diam = 0
    · exact ⟨a, a, .nil, by simp [hd], by simp⟩
    · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (hab ▸ hd)
      exact ⟨a, b, p, hp.trans hab, hp⟩
  refine ⟨fun i ↦ p.getVert (r * i.val), fun i j ↦ ?_⟩
  rw [p.dist_getVert_eq hshort, Nat.dist_mul_left]
  · exact (Nat.mul_le_mul_left r (by omega : i.val ≤ m)).trans (h.trans_eq hp.symm)
  · exact (Nat.mul_le_mul_left r (by omega : j.val ≤ m)).trans (h.trans_eq hp.symm)

/-- In a graph of diameter `2`, two distinct nonadjacent vertices are at distance `2`. -/
theorem dist_eq_two_of_diam_eq_two (hd : G.diam = 2) {x y : V} (hne : x ≠ y)
    (hna : ¬G.Adj x y) : G.dist x y = 2 := by
  have hG := ediam_ne_top_of_diam_ne_zero (G := G) (by omega)
  have hle := dist_le_diam hG (u := x) (v := y)
  have hlt := (preconnected_of_ediam_ne_top hG x y).one_lt_dist_of_ne_of_not_adj hne hna
  omega

/-- A graph of nonzero diameter is connected: Mathlib gives a disconnected graph the diameter `0`
(`SimpleGraph.diam_eq_zero_of_not_connected`). -/
theorem connected_of_diam_ne_zero (h : G.diam ≠ 0) : G.Connected :=
  Not.imp_symm diam_eq_zero_of_not_connected h

end SimpleGraph
