/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Neighbours and distances along shortest walks

The penultimate vertex of a shortest walk is one step closer to its start, so a vertex at positive
distance from `x` has a neighbour one step closer to `x`. On a finite vertex type, the neighbours
of `y` split by their distance from `x` into those one step closer, at the same distance and one
step further away.

Removing a leaf preserves distances between the remaining vertices, and distances from the leaf
are one more than distances from its neighbour. These facts support leaf-removal arguments.

If every vertex has finitely many neighbours, then every ball of finite radius is finite: a vertex
of the ball of radius `n + 1` is the centre or a neighbour of a vertex of the ball of radius `n`.
The same holds in every subgraph of such a graph.

If the connected component of `x` is infinite and the ball of radius `n` around `x` is finite, then
a shortest path from `x` to a vertex outside this ball has length at least `n`, and its first `n`
steps form a path of length `n`.

Vertices spaced evenly along a shortest walk have pairwise distances proportional to the distances
between their indices. With spacing `3` their closed neighbourhoods are disjoint, so a large minimum
degree forces distances to be small.

## Main results

* `SimpleGraph.Walk.dist_getVert_eq`: distances along a shortest walk equal the distances
  between the vertex indices.
* `SimpleGraph.exists_dist_eq_mul_of_mul_le_dist`: for `r * m ≤ G.dist x y` there are `m + 1`
  vertices `c i` with `G.dist (c i) (c j) = r * Nat.dist i j`.
* `SimpleGraph.Walk.dist_add_dist_eq_of_mem_support`: the vertices of a shortest walk lie between
  its endpoints.
* `SimpleGraph.dist_eq_zero_of_not_preconnected_of_dist_triangle`: if the graph distance of a
  graph that is not preconnected satisfies the triangle inequality, then it vanishes.
* `SimpleGraph.exists_adj_dist_add_one_eq`, `SimpleGraph.exists_adj_dist_eq`: a vertex at
  positive distance from another has a neighbour one step closer to it.
* `SimpleGraph.Preconnected.exists_adj_adj_not_adj_ne` finds two distinct nonadjacent neighbours
  of a vertex in a preconnected graph that is not complete.
* `SimpleGraph.Adj.dist_le_two`: two vertices joined by a walk of two edges are at distance at
  most `2`.
* `SimpleGraph.Walk.exists_mem_support_dist_eq`: along a walk from `u` to `v`, the distance from
  a fixed vertex takes every value from its value at `u` up to its value at `v`.
* `SimpleGraph.card_adj_dist_add_card_add_card_eq_degree`: the degree of `y` is the number of its
  neighbours `z` with `dist x z + 1 = dist x y` (one step closer to `x`), `dist x z = dist x y`
  and `dist x z = dist x y + 1` (one step further away).
* `SimpleGraph.Preconnected.card_dist_eq_zero_eq_one`: in a preconnected graph `x` is the only
  vertex at distance `0` from `x`.
* `SimpleGraph.card_dist_eq_one_eq_degree`, `SimpleGraph.card_adj_dist_eq_one_eq_degree`: the
  neighbours of `y` are the vertices at distance `1`, so there are `degree y` of them.
* `SimpleGraph.card_adj_dist_add_one_eq_card_sub_one`: if `y` is reachable from `x`, the
  neighbours of `y` one step closer to `x` are those at distance `dist x y - 1` from `x`.
* `SimpleGraph.card_adj_dist_eq_one_eq_card_commonNeighbors`: the neighbours of `y` at distance
  `1` from `x` are the common neighbours of `x` and `y`.
* `SimpleGraph.card_adj_dist_eq_zero_eq_ite`: if `y` is reachable from `x`, it has one neighbour
  at distance `0` from `x` when `x` and `y` are adjacent, and none otherwise.
* `SimpleGraph.sum_card_adj_dist_eq_add_one_eq_sum`: the edges between the vertices at distance
  `i` and at distance `i + 1` from `x`, counted from both ends.
* `SimpleGraph.one_le_card_adj_dist_add_one_eq`: a vertex at positive distance from `x` has at
  least one neighbour one step closer to `x`.
* `SimpleGraph.card_adj_eq_of_mul_card_le`: if each vertex at distance `i` from `x` has at most
  `m` neighbours one step further, and the vertices at distance `i + 1` are at least `m` times as
  many, then these counts are exact and each vertex at distance `i + 1` has one neighbour at
  distance `i`.
* `SimpleGraph.sum_card_dist_eq_and_dist_eq_add_one`,
  `SimpleGraph.card_dist_lt_and_dist_eq_add_one_or_eq_add`: the vertices at distance less than `t`
  from `x` and one step further from `y`, counted by their distance from `x`, and the vertices for
  which this holds for `x` and `y` in one of the two orders, counted by which is nearer.
* `SimpleGraph.Reachable.dist_eq_dist_add_one_of_forall_adj_eq`: distances from a leaf are one
  more than distances from its neighbour.
* `SimpleGraph.Preconnected.dist_induce_compl_singleton_of_degree_eq_one`: deleting a leaf
  preserves distances between the remaining vertices.
* `SimpleGraph.finite_ball`: if every vertex has finitely many neighbours, then every ball of
  finite radius is finite.
* `SimpleGraph.finite_ball_of_le`: in a subgraph of a graph whose vertices have finitely many
  neighbours, every ball of finite radius is finite.
* `SimpleGraph.exists_isPath_length_eq_of_infinite_supp`: if the connected component of `x` is
  infinite and the ball of radius `n` around `x` is finite, then some path of length `n` starts
  at `x`.
* `SimpleGraph.disjoint_ball_of_add_le_edist_add_one`: open balls whose radii sum to at most one
  more than the extended distance between their centres are disjoint.
* `SimpleGraph.not_adj_of_add_le_edist_of_mem_ball`: no edge joins open balls whose radii sum
  to at most the extended distance between their centres.
* `SimpleGraph.dist_div_three_add_one_mul_minDegree_add_one_le_card`: a finite graph has at least
  `(G.dist x y / 3 + 1) * (G.minDegree + 1)` vertices.
* `SimpleGraph.edist_le_half_length_of_mem_support`: every vertex visited by a closed walk `p` at
  `v` lies at extended distance at most `p.length / 2` from `v`.
* `SimpleGraph.le_edist_iff_forall_walk`: lower bounds of the extended distance are the lower bounds
  of the lengths of the walks.

The leaf-distance lemmas are adapted from the file
`ASGT/SpanningTreesAndResistance/TreeDistance.lean`, and the distance-`0` and distance-`1`
counts from the file `ASGT/AssociationSchemesAndDistanceRegularGraphs/DistanceRegular.lean`, of
the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Distances between vertices of a shortest walk are the distances between their indices. -/
theorem Walk.dist_getVert_eq {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, Nat.dist_comm]
    exact this hj hi (by omega)
  have hshort := length_eq_dist_of_subwalk hp
    (((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i))
  simpa only [Walk.take_length, Walk.drop_length, inf_eq_left.mpr (Nat.sub_le_sub_right hj i),
    Walk.drop_getVert, Nat.add_sub_of_le hij, Nat.dist_eq_sub_of_le hij] using hshort.symm

/-- If `r * m ≤ G.dist x y`, there is an indexed family of `m + 1` vertices `c i` with
`G.dist (c i) (c j) = r * Nat.dist i j` for all `i` and `j`. The formula holds also when `r = 0` or
`m = 0`. -/
theorem exists_dist_eq_mul_of_mul_le_dist {x y : V} {r m : ℕ} (h : r * m ≤ G.dist x y) :
    ∃ c : Fin (m + 1) → V, ∀ i j, G.dist (c i) (c j) = r * Nat.dist i.val j.val := by
  by_cases hd : G.dist x y = 0
  · refine ⟨fun _ ↦ x, fun i j ↦ ?_⟩
    obtain rfl | rfl := Nat.mul_eq_zero.mp (Nat.le_zero.mp (hd ▸ h))
    · simp
    · simp
  · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero hd
    have hle (i : Fin (m + 1)) : r * i.val ≤ p.length :=
      (Nat.mul_le_mul_left r (by lia)).trans (h.trans_eq hp.symm)
    exact ⟨fun i ↦ p.getVert (r * i.val), fun i j ↦ by
      rw [p.dist_getVert_eq hp (hle i) (hle j), Nat.dist_mul_left]⟩

/-- The vertices of a shortest walk from `u` to `v` lie between `u` and `v`. -/
theorem Walk.dist_add_dist_eq_of_mem_support {u v w : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.1 hw
  have h₀ := Walk.dist_getVert_eq hp (Nat.zero_le _) hn
  have h₁ := Walk.dist_getVert_eq hp hn le_rfl
  rw [Walk.getVert_zero, Nat.dist_eq_sub_of_le (Nat.zero_le _)] at h₀
  rw [Walk.getVert_length, Nat.dist_eq_sub_of_le hn] at h₁
  omega

/-- If a graph is not preconnected and its graph distance satisfies the triangle inequality, then
the graph distance vanishes. -/
theorem dist_eq_zero_of_not_preconnected_of_dist_triangle (hG : ¬G.Preconnected)
    (htri : ∀ u v w, G.dist u w ≤ G.dist u v + G.dist v w) (x y : V) : G.dist x y = 0 := by
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬G.Reachable u v := by simpa [Preconnected] using hG
  -- Vertices in different components are at graph distance `0`.
  have hu (z : V) : G.dist z u = 0 := by
    by_cases hz : G.Reachable z u
    · have := htri z v u
      rwa [dist_eq_zero_of_not_reachable fun h ↦ huv (hz.symm.trans h),
        dist_eq_zero_of_not_reachable fun h ↦ huv h.symm, Nat.le_zero] at this
    · exact dist_eq_zero_of_not_reachable hz
  simpa [hu, dist_comm (u := u)] using htri x u y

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

/-- Two vertices joined by a walk of two edges are at distance at most `2`. -/
theorem Adj.dist_le_two {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : G.dist a c ≤ 2 :=
  G.dist_le (.cons hab (.cons hbc .nil))

/-- Along a walk from `u` to `v`, the distance from `x` takes every value from its value at `u` up
to its value at `v`, since the distances from `x` of adjacent vertices differ by at most one. -/
theorem Walk.exists_mem_support_dist_eq {x u v : V} (p : G.Walk u v) {j : ℕ}
    (hu : G.dist x u ≤ j) (hv : j ≤ G.dist x v) : ∃ w ∈ p.support, G.dist x w = j := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons a b c h q ih =>
    by_cases ha : G.dist x a = j
    · exact ⟨a, Walk.start_mem_support _, ha⟩
    have hb : G.dist x b ≤ j := by
      rcases h.diff_dist_adj (u := x) with hb | hb | hb <;> omega
    obtain ⟨w, hw, hwj⟩ := ih hb hv
    exact ⟨w, Walk.support_cons h q ▸ List.mem_cons_of_mem a hw, hwj⟩

/-- If `y` is the only neighbour of `x`, then every vertex `b ≠ x` reachable from `x` is one step
farther from `x` than from `y`. -/
theorem Reachable.dist_eq_dist_add_one_of_forall_adj_eq {V : Type*} {G : SimpleGraph V}
    {x y b : V} (h : G.Reachable x b) (hx : ∀ z, G.Adj x z → z = y) (hb : b ≠ x) :
    G.dist x b = G.dist y b + 1 := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hb
  | cons hxz q =>
    obtain rfl := hx _ hxz
    obtain ⟨r, hr⟩ := q.reachable.exists_walk_length_eq_dist
    have h₁ := G.dist_le q
    have h₂ := G.dist_le (Walk.cons hxz r)
    rw [Walk.length_cons] at hp h₂
    omega

/-- Deleting a vertex of degree one from a preconnected graph preserves distances between the
remaining vertices. -/
theorem Preconnected.dist_induce_compl_singleton_of_degree_eq_one (hG : G.Preconnected)
    {x : V} [Fintype (G.neighborSet x)] (hx : G.degree x = 1)
    (a b : ({x}ᶜ : Set V)) : (G.induce ({x}ᶜ : Set V)).dist a b = G.dist a.val b.val := by
  obtain ⟨_, _, hx'⟩ := degree_eq_one_iff_existsUnique_adj.1 hx
  obtain ⟨p, hp, hlen⟩ := (hG a.val b.val).exists_path_of_dist
  have hsub : ∀ w ∈ p.support, w ∈ ({x}ᶜ : Set V) := fun w hw hwx ↦
    hp.isTrail.notMem_support_of_subsingleton_neighborSet (fun h ↦ a.property h.symm)
      (fun h ↦ b.property h.symm) (fun z hz w hw ↦ (hx' z hz).trans (hx' w hw).symm)
      (Set.mem_singleton_iff.1 hwx ▸ hw)
  obtain ⟨r, hr⟩ := (p.induce ({x}ᶜ : Set V) hsub).reachable.exists_walk_length_eq_dist
  refine le_antisymm ?_ ?_
  · exact ((G.induce ({x}ᶜ : Set V)).dist_le (p.induce _ hsub)).trans_eq
      ((Walk.length_induce hsub).trans hlen)
  · exact (G.dist_le (r.map (Embedding.induce _).toHom)).trans_eq ((r.length_map _).trans hr)

/-- If every vertex has finitely many neighbours, then every ball of finite radius is finite. -/
theorem finite_ball (hfin : ∀ v, (G.neighborSet v).Finite) (x : V) (n : ℕ) :
    (G.ball x n).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ((ih.biUnion fun u _ => hfin u).insert x).subset fun v hv => ?_
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (mem_ball.mp hv).ne_top
    obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | nil => exact Set.mem_insert _ _
    | cons h q =>
      refine Set.mem_insert_of_mem _ (Set.mem_biUnion (mem_ball.mpr ?_) h.symm)
      have hv' := mem_ball.mp hv
      rw [← hk, ← hp, Walk.length_cons] at hv'
      have hlt : q.length < n := by simpa using hv'
      exact (edist_le q).trans_lt (by exact_mod_cast hlt)

/-- If every vertex of `H` has finitely many neighbours, then in every subgraph `G ≤ H` every
ball of finite radius is finite. -/
theorem finite_ball_of_le {H : SimpleGraph V} (hfin : ∀ v, (H.neighborSet v).Finite)
    (hle : G ≤ H) (x : V) (n : ℕ) : (G.ball x n).Finite :=
  finite_ball (fun v => (hfin v).subset (neighborSet_mono hle v)) x n

/-- Every vertex in the component of `x` appears at a finite radius. -/
theorem iUnion_ball_natCast_add_one (G : SimpleGraph V) (x : V) :
    (⋃ n : ℕ, G.ball x (n + 1)) = (G.connectedComponentMk x).supp := by
  rw [← ball_top]
  refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ ball_mono le_top) fun v hv ↦ ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mem_ball.mp hv).ne
  exact Set.mem_iUnion.mpr ⟨n, by simp [← hn, ENat.lt_natCast_add_one_iff]⟩

/-- In a locally finite graph the component of each vertex is countable. -/
theorem countable_connectedComponentMk_supp (hfin : ∀ v, (G.neighborSet v).Finite) (x : V) :
    (G.connectedComponentMk x).supp.Countable := by
  rw [← iUnion_ball_natCast_add_one]
  exact Set.countable_iUnion fun n ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using (finite_ball hfin x (n + 1)).countable

/-- An isomorphism maps each ball bijectively onto the ball about the image centre. -/
theorem Iso.bijOn_ball {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (x : V) (r : ℕ∞) :
    Set.BijOn e (G.ball x r) (H.ball (e x) r) := by
  have h : G.ball x r = e ⁻¹' H.ball (e x) r := by ext; simp [e.edist_eq]
  rw [h]
  exact e.bijective.bijOn_preimage

/-- An isomorphism of finite graphs preserves the sum of the distances to all vertices. -/
@[simp]
theorem Iso.sum_dist_eq {W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : ∑ u, H.dist u (e v) = ∑ u, G.dist u v :=
  (Fintype.sum_equiv e.toEquiv _ _ fun u ↦ (e.dist_eq u v).symm).symm

/-- If the connected component of `x` is infinite and the ball of radius `n` around `x` is
finite, then some path of length `n` starts at `x`. -/
theorem exists_isPath_length_eq_of_infinite_supp {x : V} {n : ℕ}
    (hball : (G.ball x n).Finite) (h : (G.connectedComponentMk x).supp.Infinite) :
    ∃ q : Σ y, G.Walk x y, q.2.IsPath ∧ q.2.length = n := by
  obtain ⟨v, hv, hvb⟩ := (h.sdiff hball).nonempty
  have hr : G.Reachable x v := by
    simpa [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm] using hv
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  rw [mem_ball, not_lt, edist_comm, ← hr.coe_dist_eq_edist] at hvb
  have hn : n ≤ G.dist x v := by exact_mod_cast hvb
  exact ⟨⟨_, p.take n⟩, hp.take n, by simp only [Walk.take_length]; omega⟩

/-- An extended number is at most the extended distance between two vertices iff it is at most the
length of every walk between them. -/
theorem le_edist_iff_forall_walk {u v : V} {n : ℕ∞} :
    n ≤ G.edist u v ↔ ∀ p : G.Walk u v, n ≤ p.length := by
  rw [edist_eq_sInf, le_sInf_iff, Set.forall_mem_range]

/-- Open balls whose radii sum to at most one more than the extended distance between their
centres are disjoint. Infinite radii and centres in different components are allowed. -/
theorem disjoint_ball_of_add_le_edist_add_one {a b : V} {r s : ℕ∞}
    (h : r + s ≤ G.edist a b + 1) : Disjoint (G.ball a r) (G.ball b s) := by
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  rw [mem_ball] at hx hy
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hx)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hy)
  have htri : G.edist a b ≤ d + e := by
    rw [hd, he]
    exact (G.edist_triangle (v := x)).trans_eq (by rw [edist_comm])
  obtain ⟨f, hf⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) htri)
  have hle : ((d + 1 + (e + 1) : ℕ) : ℕ∞) ≤ f + 1 := by
    push_cast
    exact (add_le_add (Order.add_one_le_of_lt (hd ▸ hx)) (Order.add_one_le_of_lt (he ▸ hy))).trans
      (hf ▸ h)
  rw [← hf] at htri
  norm_cast at hle htri
  omega

open Finset in
/-- A finite graph has at least `(G.dist x y / 3 + 1) * (G.minDegree + 1)` vertices, for any
vertices `x` and `y`, where `G.dist x y / 3` is rounded down. So a large minimum degree forces
distances to be small. -/
theorem dist_div_three_add_one_mul_minDegree_add_one_le_card [Fintype V] [DecidableRel G.Adj]
    (x y : V) : (G.dist x y / 3 + 1) * (G.minDegree + 1) ≤ Fintype.card V := by
  classical
  -- vertices with spacing `3` along a shortest walk have disjoint closed neighbourhoods
  obtain ⟨c, hc⟩ := exists_dist_eq_mul_of_mul_le_dist (Nat.mul_div_le (G.dist x y) 3)
  have hdisj : ((univ : Finset (Fin (G.dist x y / 3 + 1))) : Set _).PairwiseDisjoint
      fun i ↦ insert (c i) (G.neighborFinset (c i)) := by
    intro i _ j _ hij
    have hd : 3 ≤ G.dist (c i) (c j) := by
      rw [hc]
      exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne (Fin.val_ne_of_ne hij))
    rw [Function.onFun, ← disjoint_coe, coe_insert, coe_insert, coe_neighborFinset,
      coe_neighborFinset, ← ball_two, ← ball_two]
    refine disjoint_ball_of_add_le_edist_add_one ?_
    exact le_trans (by exact_mod_cast Nat.succ_le_succ hd)
      (add_le_add_left G.natCast_dist_le_edist 1)
  calc (G.dist x y / 3 + 1) * (G.minDegree + 1)
      = ∑ _i : Fin (G.dist x y / 3 + 1), (G.minDegree + 1) := by simp
    _ ≤ ∑ i, #(insert (c i) (G.neighborFinset (c i))) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (G.minDegree_le_degree _) 1
    _ = #(univ.biUnion fun i ↦ insert (c i) (G.neighborFinset (c i))) := (card_biUnion hdisj).symm
    _ ≤ Fintype.card V := card_le_univ _

/-- No edge joins open balls whose radii sum to at most the extended distance between their
centres. -/
theorem not_adj_of_add_le_edist_of_mem_ball {a b x y : V} {r s : ℕ∞}
    (h : r + s ≤ G.edist a b) (hx : x ∈ G.ball a r) (hy : y ∈ G.ball b s) : ¬G.Adj x y := by
  intro hxy
  have hy' : x ∈ G.ball b (s + 1) := by
    rw [mem_ball] at hy ⊢
    calc G.edist x b ≤ G.edist x y + G.edist y b := G.edist_triangle
      _ = G.edist y b + 1 := by rw [edist_eq_one_iff_adj.mpr hxy, add_comm]
      _ < s + 1 := ENat.add_lt_add_iff_right ENat.one_ne_top |>.mpr hy
  have hdisj := disjoint_ball_of_add_le_edist_add_one (G := G) (r := r) (s := s + 1)
    (by rw [← add_assoc]; gcongr)
  exact Set.disjoint_left.mp hdisj hx hy'

/-- Every vertex visited by a closed walk `p` at `v` lies at extended distance at most
`p.length / 2` from `v`. -/
theorem edist_le_half_length_of_mem_support {v w : V} {p : G.Walk v v} (hw : w ∈ p.support) :
    G.edist v w ≤ ((p.length / 2 : ℕ) : ℕ∞) := by
  classical
  have hsum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    simpa only [← Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  by_cases hle : (p.takeUntil w hw).length ≤ p.length / 2
  · exact (G.edist_le (p.takeUntil w hw)).trans (Nat.cast_le.2 hle)
  · have hle' : (p.dropUntil w hw).reverse.length ≤ p.length / 2 := by
      rw [Walk.length_reverse]
      omega
    exact (G.edist_le (p.dropUntil w hw).reverse).trans (Nat.cast_le.2 hle')

section Count

open Finset

variable [Fintype V] [DecidableRel G.Adj]

/-- The neighbours of `y` split by their distance from `x` into those one step closer, those at
the same distance and those one step further away. -/
theorem card_adj_dist_add_card_add_card_eq_degree (x y : V) :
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

omit [DecidableRel G.Adj] in
/-- In a preconnected graph `x` is the only vertex at distance `0` from `x`. -/
theorem Preconnected.card_dist_eq_zero_eq_one (hG : G.Preconnected) (x : V) :
    #{y | G.dist x y = 0} = 1 :=
  card_eq_one.2 ⟨x, by ext y; simp [(hG x y).dist_eq_zero_iff, eq_comm (a := y)]⟩

/-- There are `degree y` vertices at distance `1` from `y`: they are the neighbours of `y`. -/
theorem card_dist_eq_one_eq_degree (y : V) : #{z | G.dist y z = 1} = G.degree y := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact congrArg card (filter_congr fun z _ ↦ dist_eq_one_iff_adj)

/-- The neighbours of `y` are exactly the vertices at distance `1` from `y`. -/
theorem card_adj_dist_eq_one_eq_degree (y : V) :
    #{z | G.Adj y z ∧ G.dist y z = 1} = G.degree y := by
  rw [← card_dist_eq_one_eq_degree]
  exact congrArg card (filter_congr fun z _ ↦ and_iff_right_of_imp dist_eq_one_iff_adj.1)

/-- If `y` is reachable from `x`, the neighbours of `y` one step closer to `x` are those at
distance `dist x y - 1` from `x`; for `x = y` both sets are empty. -/
theorem card_adj_dist_add_one_eq_card_sub_one {x y : V} (hxy : G.Reachable x y) :
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} =
      #{z | G.Adj y z ∧ G.dist x z = G.dist x y - 1} := by
  refine congrArg card (filter_congr fun z _ ↦ and_congr_right fun hyz ↦ ⟨by omega, fun h ↦ ?_⟩)
  obtain hd | hd := eq_or_ne (G.dist x y) 0
  · rw [hd, Nat.zero_sub, (hxy.trans hyz.reachable).dist_eq_zero_iff] at h
    rw [hxy.dist_eq_zero_iff] at hd
    exact absurd (hd ▸ h) hyz.ne
  · omega

/-- The neighbours of `y` at distance `1` from `x` are the common neighbours of `x` and `y`. -/
theorem card_adj_dist_eq_one_eq_card_commonNeighbors (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = 1} = Fintype.card (G.commonNeighbors x y) := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl V) fun z ↦ ?_)
  simp only [Equiv.refl_apply, mem_commonNeighbors, dist_eq_one_iff_adj, and_comm]

/-- If `y` is reachable from `x`, its only possible neighbour at distance `0` from `x` is `x`
itself: there is one such neighbour when `x` and `y` are adjacent, and none otherwise. -/
theorem card_adj_dist_eq_zero_eq_ite {x y : V} (hxy : G.Reachable x y) :
    #{z | G.Adj y z ∧ G.dist x z = 0} = if G.Adj x y then 1 else 0 := by
  split_ifs with ha
  · refine card_eq_one.2 ⟨x, ?_⟩
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hz
      exact ((hxy.trans hz.1.reachable).dist_eq_zero_iff.1 hz.2).symm
    · rintro rfl
      exact ⟨ha.symm, by simp⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ ha ?_)
    exact ((hxy.trans hz.1.reachable).dist_eq_zero_iff.1 hz.2) ▸ hz.1.symm

/-- The edges from the vertices at distance `i` from `x` to the vertices at distance `i + 1`,
counted at both ends: the number of neighbours one step further from `x`, summed over the
vertices at distance `i`, equals the number of neighbours one step closer to `x`, summed over the
vertices at distance `i + 1`. -/
theorem sum_card_adj_dist_eq_add_one_eq_sum (x : V) (i : ℕ) :
    ∑ v ∈ ({v | G.dist x v = i} : Finset V), #{z | G.Adj v z ∧ G.dist x z = G.dist x v + 1} =
      ∑ w ∈ ({w | G.dist x w = i + 1} : Finset V),
        #{z | G.Adj w z ∧ G.dist x z + 1 = G.dist x w} := by
  classical
  convert sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := G.Adj)
    (s := ({v | G.dist x v = i} : Finset V)) (t := ({w | G.dist x w = i + 1} : Finset V))
    using 1
  · refine sum_congr rfl fun v hv ↦ congrArg card ?_
    simp only [mem_filter, mem_univ, true_and] at hv
    ext z
    simp [bipartiteAbove, hv, and_comm]
  · refine sum_congr rfl fun w hw ↦ congrArg card ?_
    simp only [mem_filter, mem_univ, true_and] at hw
    ext z
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨by omega, h.symm⟩
    · rintro ⟨h, h'⟩; exact ⟨h'.symm, by omega⟩

/-- A vertex `w` that is not at distance `0` from `x` has a neighbour one step closer to `x`. -/
theorem one_le_card_adj_dist_add_one_eq {x w : V} (hw : G.dist x w ≠ 0) :
    1 ≤ #{z | G.Adj w z ∧ G.dist x z + 1 = G.dist x w} := by
  obtain ⟨u, hu, hdu⟩ := exists_adj_dist_add_one_eq hw
  exact one_le_card.mpr ⟨u, by simp [hu.symm, hdu]⟩

/-- Suppose that each vertex at distance `i` from `x` has at most `m` neighbours at distance
`i + 1`, and that there are at least `m` times as many vertices at distance `i + 1` as at
distance `i`. Then each vertex at distance `i` has exactly `m` neighbours at distance `i + 1`,
and each vertex at distance `i + 1` has exactly one neighbour at distance `i`. -/
theorem card_adj_eq_of_mul_card_le {x : V} {i m : ℕ}
    (hle : ∀ v, G.dist x v = i → #{z | G.Adj v z ∧ G.dist x z = G.dist x v + 1} ≤ m)
    (hcard : m * #({v | G.dist x v = i} : Finset V) ≤ #({w | G.dist x w = i + 1} : Finset V)) :
    (∀ v, G.dist x v = i → #{z | G.Adj v z ∧ G.dist x z = G.dist x v + 1} = m) ∧
      ∀ w, G.dist x w = i + 1 → #{z | G.Adj w z ∧ G.dist x z + 1 = G.dist x w} = 1 := by
  have hpar (w : V) (hw : w ∈ ({w | G.dist x w = i + 1} : Finset V)) :
      1 ≤ #{z | G.Adj w z ∧ G.dist x z + 1 = G.dist x w} :=
    one_le_card_adj_dist_add_one_eq (by rw [(mem_filter.mp hw).2]; omega)
  have hle' (v : V) (hv : v ∈ ({v | G.dist x v = i} : Finset V)) :
      #{z | G.Adj v z ∧ G.dist x z = G.dist x v + 1} ≤ m := hle v (by simpa using hv)
  have h1 := sum_le_sum hpar
  have h2 := sum_le_sum hle'
  have h3 := sum_card_adj_dist_eq_add_one_eq_sum (G := G) x i
  simp only [sum_const, smul_eq_mul, mul_one] at h1 h2
  rw [mul_comm] at hcard
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · exact (sum_eq_sum_iff_of_le hle').mp (by rw [sum_const, smul_eq_mul]; omega) v
      (by simpa using hv)
  · exact ((sum_eq_sum_iff_of_le hpar).mp (by rw [sum_const, smul_eq_mul, mul_one]; omega) w
      (by simpa using hw)).symm

omit [DecidableRel G.Adj] in
/-- The vertices at distance less than `t` from `x` and one step further from `y`, counted by their
distance from `x`. -/
theorem sum_card_dist_eq_and_dist_eq_add_one (t : ℕ) (x y : V) :
    ∑ i ∈ range t, #{v | G.dist x v = i ∧ G.dist y v = i + 1} =
      #{v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1} := by
  rw [card_eq_sum_card_fiberwise (f := G.dist x) (t := range t)
    fun v hv ↦ by simpa using (mem_filter.1 hv).2.1]
  refine sum_congr rfl fun i hi ↦ congrArg card ?_
  rw [mem_range] at hi
  ext v
  simp only [mem_filter, mem_univ, true_and]
  omega

omit [DecidableRel G.Adj] in
/-- The vertices at distance less than `t` from one of `x` and `y` and one step further from the
other, counted by which of the two is nearer. -/
theorem card_dist_lt_and_dist_eq_add_one_or_eq_add (t : ℕ) (x y : V) :
    #{v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1 ∨
      G.dist y v < t ∧ G.dist x v = G.dist y v + 1} =
    #{v | G.dist x v < t ∧ G.dist y v = G.dist x v + 1} +
      #{v | G.dist y v < t ∧ G.dist x v = G.dist y v + 1} := by
  classical
  rw [filter_or, card_union_of_disjoint (disjoint_filter.mpr fun v _ hv hv' ↦ by omega)]

end Count

/-- In a preconnected graph that is not complete, some vertex has two distinct nonadjacent
neighbours. -/
theorem Preconnected.exists_adj_adj_not_adj_ne (hG : G.Preconnected) (htop : G ≠ ⊤) :
    ∃ u v w, G.Adj v u ∧ G.Adj v w ∧ ¬G.Adj u w ∧ u ≠ w := by
  obtain ⟨a, b, hab, h⟩ := ne_top_iff_exists_not_adj.mp htop
  obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
  obtain ⟨u, v, w, huv, hvw, huw, hne⟩ :=
    Walk.exists_adj_adj_not_adj_ne hp ((hG a b).one_lt_dist_of_ne_of_not_adj hab h)
  exact ⟨u, v, w, huv.symm, hvw, huw, hne⟩

/-- Two vertices at distance `2` have a common neighbour. -/
theorem exists_adj_of_dist_eq_two {p q : V} (h : G.dist p q = 2) : ∃ L, G.Adj p L ∧ G.Adj q L := by
  obtain ⟨L, hpL, hLq⟩ := exists_adj_dist_eq (i := 1) h
  exact ⟨L, hpL, (dist_eq_one_iff_adj.1 hLq).symm⟩

/-- Two distinct non-adjacent vertices with a common neighbour are at distance `2`. -/
theorem dist_eq_two_of_adj_of_not_adj {p q L : V} (hpq : p ≠ q) (h : ¬G.Adj p q)
    (hpL : G.Adj p L) (hqL : G.Adj q L) : G.dist p q = 2 := by
  have he : G.edist p q = 2 := edist_eq_two_iff.2 ⟨hpq, h, ⟨L, hpL, hqL⟩⟩
  simp [dist, he]

end SimpleGraph
