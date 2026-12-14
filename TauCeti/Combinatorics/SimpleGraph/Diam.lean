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
which provides a pair at distance `diam` (`SimpleGraph.exists_dist_eq_diam`). The file also
records that a graph of nonzero diameter is connected.

## Main results

* `SimpleGraph.exists_dist_eq_and_dist_eq_sub_of_le_dist`: split a distance at any index.
* `SimpleGraph.exists_dist_eq_of_le_diam`: for `i ≤ G.diam` there are vertices at distance `i`.
* `SimpleGraph.dist_eq_two_of_diam_eq_two`: in a graph of diameter `2`, distinct nonadjacent
  vertices are at distance `2`.
* `SimpleGraph.connected_of_diam_ne_zero`: a graph of nonzero diameter is connected.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A prescribed distance along a shortest walk splits the endpoint distance additively.
If the endpoints are disconnected, their natural distance is zero and one can take `u`. -/
theorem exists_dist_eq_and_dist_eq_sub_of_le_dist {u v : V} {i : ℕ} (hi : i ≤ G.dist u v) :
    ∃ w, G.dist u w = i ∧ G.dist w v = G.dist u v - i := by
  by_cases h : G.dist u v = 0
  · exact ⟨u, by rw [dist_self]; omega, by omega⟩
  obtain ⟨p, hp⟩ := (Reachable.of_dist_ne_zero h).exists_walk_length_eq_dist
  have htake := (G.dist_le (p.take i)).trans (Walk.take_length p i ▸ inf_le_left)
  have hdrop := G.dist_le (p.drop i)
  have htri := (p.take i).reachable.dist_triangle_left v
  rw [Walk.drop_length] at hdrop
  exact ⟨p.getVert i, by omega, by omega⟩

/-- Every distance up to the diameter occurs: for `i ≤ G.diam` there are two vertices at distance
`i`. -/
theorem exists_dist_eq_of_le_diam [Nonempty V] {i : ℕ} (hi : i ≤ G.diam) :
    ∃ u v, G.dist u v = i := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨w, hw, _⟩ := exists_dist_eq_and_dist_eq_sub_of_le_dist (hi.trans_eq huv.symm)
  exact ⟨u, w, hw⟩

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
