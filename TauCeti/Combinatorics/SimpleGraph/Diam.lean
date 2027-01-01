/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Dist

import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

With spacing `3` the closed neighbourhoods of the chosen vertices are disjoint, so a large minimum
degree forces distances to be small.

## Main results

* `SimpleGraph.exists_dist_eq_of_le_diam`: for `i ≤ G.diam` there are vertices at distance `i`.
* `SimpleGraph.exists_dist_eq_mul_of_mul_le_diam`: for `r * m ≤ G.diam` there are `m + 1`
  vertices `c i` with `G.dist (c i) (c j) = r * Nat.dist i j`.
* `SimpleGraph.dist_eq_two_of_diam_eq_two`: in a graph of diameter `2`, distinct nonadjacent
  vertices are at distance `2`.
* `SimpleGraph.dist_div_three_add_one_mul_minDegree_add_one_le_card`: the number of vertices is at
  least `(G.dist x y / 3 + 1) * (G.minDegree + 1)`.
* `SimpleGraph.connected_of_diam_ne_zero`: a graph of nonzero diameter is connected.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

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

/-- Every distance up to the diameter occurs: for `i ≤ G.diam` there are two vertices at distance
`i`. -/
theorem exists_dist_eq_of_le_diam [Nonempty V] {i : ℕ} (hi : i ≤ G.diam) :
    ∃ u v, G.dist u v = i := by
  obtain ⟨c, hc⟩ := exists_dist_eq_mul_of_mul_le_diam (G := G) (r := i) (m := 1) (by simpa using hi)
  exact ⟨c 0, c 1, by simp [hc, Nat.dist]⟩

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

/-- A locally finite graph of finite extended diameter has finitely many vertices. -/
theorem finite_of_ediam_ne_top [G.LocallyFinite] (h : G.ediam ≠ ⊤) : Finite V := by
  cases isEmpty_or_nonempty V with
  | inl => infer_instance
  | inr hV =>
    let x := Classical.choice hV
    have hball := finite_ball (fun v ↦ (G.neighborSet v).toFinite) x (G.diam + 1)
    refine Set.finite_univ_iff.1 (hball.subset
      fun y _ ↦ mem_ball.2 ?_)
    rw [← (connected_of_ediam_ne_top h y x).coe_dist_eq_edist]
    exact_mod_cast Nat.lt_succ_of_le (dist_le_diam h (u := y) (v := x))

open Finset in
/-- Every third vertex of a shortest walk from `x` to `y` has its closed neighbourhood disjoint from
those of the others, so a graph with a pair of vertices at distance `k` has at least
`(k / 3 + 1) * (G.minDegree + 1)` vertices. -/
theorem dist_div_three_add_one_mul_minDegree_add_one_le_card [Fintype V] [DecidableRel G.Adj]
    (x y : V) : (G.dist x y / 3 + 1) * (G.minDegree + 1) ≤ Fintype.card V := by
  classical
  obtain ⟨p, hp⟩ : ∃ (z : V) (p : G.Walk x z), p.length = G.dist x z ∧ G.dist x z = G.dist x y := by
    by_cases hd : G.dist x y = 0
    · exact ⟨x, .nil, by simp [hd]⟩
    · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero hd
      exact ⟨y, p, hp, rfl⟩
  obtain ⟨p, hp, hz⟩ := hp
  rw [← hz, ← hp]
  let c (i : ℕ) : V := p.getVert (3 * i)
  have hdisj : Set.PairwiseDisjoint (range (p.length / 3 + 1) : Set ℕ)
      fun i ↦ insert (c i) (G.neighborFinset (c i)) := by
    intro i hi j hj hij
    rw [mem_coe, mem_range] at hi hj
    have hd : G.dist (c i) (c j) = Nat.dist (3 * i) (3 * j) :=
      p.dist_getVert_eq hp (by lia) (by lia)
    have hd3 : 2 < G.dist (c i) (c j) := by rw [hd, Nat.dist]; lia
    refine Finset.disjoint_left.mpr fun v hv hv' ↦ hd3.not_ge ?_
    have key {a b : V} (h : b ∈ insert a (G.neighborFinset a)) :
        ∃ q : G.Walk a b, q.length ≤ 1 := by
      obtain rfl | h := mem_insert.mp h
      · exact ⟨.nil, by simp⟩
      · exact ⟨((G.mem_neighborFinset _ _).mp h).toWalk, by simp⟩
    obtain ⟨q, hq⟩ := key hv
    obtain ⟨r, hr⟩ := key hv'
    refine (dist_le (q.append r.reverse)).trans ?_
    rw [Walk.length_append, Walk.length_reverse]
    lia
  calc (p.length / 3 + 1) * (G.minDegree + 1)
      = ∑ _i ∈ range (p.length / 3 + 1), (G.minDegree + 1) := by simp
    _ ≤ ∑ i ∈ range (p.length / 3 + 1), #(insert (c i) (G.neighborFinset (c i))) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (G.minDegree_le_degree _) 1
    _ = #((range (p.length / 3 + 1)).biUnion fun i ↦ insert (c i) (G.neighborFinset (c i))) :=
        (card_biUnion hdisj).symm
    _ ≤ Fintype.card V := card_le_univ _

end SimpleGraph
