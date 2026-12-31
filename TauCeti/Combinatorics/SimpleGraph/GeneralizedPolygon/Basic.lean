/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Diam
import TauCeti.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Generalized polygons

A generalized `m`-gon is an incidence geometry of points and lines whose incidence graph is
connected, bipartite, of diameter `m` and girth `2m`. We work directly with the incidence graph:
a simple graph `G` together with a colouring `c : G.Coloring Bool`, whose colour classes are the
points (`false`) and the lines (`true`). The point graph and the line graph are the two halves of
the distance-`2` graph of `G`.

## Main definitions

* `SimpleGraph.IsGeneralizedPolygon G m`: `G` is a generalized `m`-gon, as a bipartite graph:
  connected, `2`-colourable, of diameter `m` and extended girth `2m`, with `m ≥ 2`.
* `SimpleGraph.HasOrder G c s t`: the colouring `c` has order `(s, t)`, that is, every line has
  degree `s + 1` and every point has degree `t + 1`.
* `SimpleGraph.pointGraph G c b`: the graph on the vertices of colour `b` in which two vertices
  are adjacent when they lie at distance `2` in `G`.

## Main results

* `SimpleGraph.two_mul_edist_pointGraph`, `SimpleGraph.two_mul_dist_pointGraph`: the distance
  between two vertices of the point graph is half their distance in `G`; so the point graph of a
  connected graph is connected when the colour class is non-empty
  (`SimpleGraph.Connected.pointGraph`).
* `SimpleGraph.card_adj_dist_add_one_eq_pointGraph`,
  `SimpleGraph.card_adj_dist_eq_add_one_pointGraph`: the counts that define distance-regularity
  of the point graph, as counts in `G`.
* `SimpleGraph.IsGeneralizedPolygon.dist_le`: the distances in a generalized `m`-gon are at most
  `m`.
* `SimpleGraph.IsGeneralizedPolygon.finite`: a locally finite generalized polygon is finite.
* `SimpleGraph.IsGeneralizedPolygon.two_mul_lt_egirth`: the extended girth exceeds `2n` for `n < m`.
* `SimpleGraph.IsGeneralizedPolygon.exists_dist_eq`: every vertex of a generalized `m`-gon has a
  vertex at distance `m`.
* `SimpleGraph.IsGeneralizedPolygon.exists_apply_eq`: a generalized polygon has vertices of both
  colours.
* `SimpleGraph.IsGeneralizedPolygon.card_dist_eq_two_and`: for `m ≥ 3`, the vertices at
  distance `2` from `y` split along the neighbours of `y`.
* `SimpleGraph.IsGeneralizedPolygon.diam_pointGraph`: the point graph and the line graph of a
  generalized `m`-gon have diameter `⌊m/2⌋`.
* `SimpleGraph.IsGeneralizedPolygon.exists_dist_pointGraph_eq`: they have two vertices at distance
  `i` for every `2i ≤ m`.
* `SimpleGraph.HasOrder.of_isRegularOfDegree`: a `k`-regular graph, `k ≥ 1`, has order
  `(k - 1, k - 1)` for every `2`-colouring.

## References

* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989, §6.5.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §5.6 and §10.8.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A **generalized `m`-gon**, as a bipartite graph: connected, `2`-colourable, of diameter `m`
and extended girth `2m`, with `m ≥ 2`. -/
structure IsGeneralizedPolygon (m : ℕ) : Prop where
  two_le : 2 ≤ m
  connected : G.Connected
  colorable : G.Colorable 2
  diam_eq : G.diam = m
  egirth_eq : G.egirth = (2 * m : ℕ)

/-- A colouring has **order `(s, t)`** when lines (colour `true`) have degree `s + 1` and points
(colour `false`) have degree `t + 1`. -/
def HasOrder [G.LocallyFinite] (c : G.Coloring Bool) (s t : ℕ) : Prop :=
  ∀ v, G.degree v = if c v then s + 1 else t + 1

/-- The **point graph** (`b = false`) or **line graph** (`b = true`): the vertices of one colour,
adjacent when at distance `2`. -/
def pointGraph (c : G.Coloring Bool) (b : Bool) : SimpleGraph {v // c v = b} :=
  SimpleGraph.fromRel fun x y ↦ G.dist x y = 2

variable {G}

/-- Two vertices of the point graph are adjacent exactly when they are at distance `2` in `G`. -/
@[simp]
theorem pointGraph_adj {c : G.Coloring Bool} {b : Bool} {x y : {v // c v = b}} :
    (G.pointGraph c b).Adj x y ↔ G.dist x y = 2 := by
  rw [pointGraph, fromRel_adj, dist_comm (u := (y : V)), or_self]
  refine ⟨And.right, fun h ↦ ⟨fun hxy ↦ ?_, h⟩⟩
  simp [hxy] at h

/-- Adjacency in a point graph is decidable. -/
noncomputable instance instDecidableRelPointGraph (c : G.Coloring Bool) (b : Bool) :
    DecidableRel (G.pointGraph c b).Adj :=
  fun _ _ ↦ decidable_of_iff _ pointGraph_adj.symm

section HasOrder

variable [G.LocallyFinite] {c : G.Coloring Bool} {s t : ℕ}

/-- The defining property of a colouring of order `(s, t)`. -/
theorem hasOrder_iff :
    G.HasOrder c s t ↔ ∀ v, G.degree v = if c v then s + 1 else t + 1 := Iff.rfl

/-- In a colouring of order `(s, t)`, every line has degree `s + 1`. -/
theorem HasOrder.degree_of_true (h : G.HasOrder c s t) {v : V} (hv : c v = true) :
    G.degree v = s + 1 := by
  simpa [hv] using h v

/-- In a colouring of order `(s, t)`, every point has degree `t + 1`. -/
theorem HasOrder.degree_of_false (h : G.HasOrder c s t) {v : V} (hv : c v = false) :
    G.degree v = t + 1 := by
  simpa [hv] using h v

/-- A colouring of order `(s, s)` makes the graph `(s + 1)`-regular. -/
theorem HasOrder.isRegularOfDegree (h : G.HasOrder c s s) : G.IsRegularOfDegree (s + 1) :=
  fun v ↦ by simpa using h v

/-- A `k`-regular graph, `k ≥ 1`, has order `(k - 1, k - 1)` for every `2`-colouring. -/
theorem HasOrder.of_isRegularOfDegree {k : ℕ} (hk : 1 ≤ k) (hG : G.IsRegularOfDegree k) :
    G.HasOrder c (k - 1) (k - 1) :=
  fun v ↦ by
    rw [hG.degree_eq, Nat.sub_add_cancel hk]
    split <;> rfl

/-- Exchanging the two colours exchanges the order `(s, t)` to `(t, s)`. -/
theorem HasOrder.swap (h : G.HasOrder c s t) :
    G.HasOrder (G.recolorOfEquiv Equiv.boolNot c) t s :=
  hasOrder_iff.2 fun v ↦ by
    rw [hasOrder_iff.1 h v]
    cases hcv : c v <;> simp [hcv]

end HasOrder

section PointGraphDist

variable {c : G.Coloring Bool} {b : Bool}

/-- Two vertices of the point graph are at most twice as far apart in `G` as in the point
graph. -/
private theorem edist_le_two_mul_edist_pointGraph (x y : {v // c v = b}) :
    G.edist x y ≤ 2 * (G.pointGraph c b).edist x y := by
  by_cases hr : (G.pointGraph c b).Reachable x y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]
    clear hp hr
    induction p with
    | nil => simp
    | @cons u v w h p ih =>
      have h2 : G.edist u v = 2 := by
        have hd := pointGraph_adj.1 h
        rw [← (Reachable.of_dist_ne_zero (by omega)).coe_dist_eq_edist, hd, Nat.cast_ofNat]
      calc G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
        _ ≤ 2 + 2 * p.length := add_le_add h2.le ih
        _ = 2 * (Walk.cons h p).length := by rw [Walk.length_cons]; push_cast; ring
  · rw [edist_eq_top_of_not_reachable hr]
    simp

/-- Two vertices of the point graph at distance `2n` in `G` are at distance at most `n` in the
point graph. -/
private theorem edist_pointGraph_le {x y : {v // c v = b}} {n : ℕ}
    (h : G.dist x y = 2 * n) (hr : G.Reachable x y) : (G.pointGraph c b).edist x y ≤ n := by
  induction n generalizing y with
  | zero =>
    rw [Nat.mul_zero, hr.dist_eq_zero_iff] at h
    simp [Subtype.ext h]
  | succ n ih =>
    obtain ⟨w, hyw, hwx⟩ := exists_adj_dist_eq (G := G) (x := y) (y := x) (i := 2 * n + 1)
      (by rw [dist_comm, h]; ring)
    obtain ⟨z, hwz, hzx⟩ := exists_adj_dist_eq (G := G) (x := w) (y := x) (i := 2 * n) hwx
    have hxz : G.dist x z = 2 * n := by rw [dist_comm, hzx]
    have hz : c z = b := by
      have hrz : G.Reachable x z := hr.trans (hyw.reachable.trans hwz.reachable)
      exact (c.eq_of_even_dist hrz (by rw [hxz]; exact even_two_mul n)).symm.trans x.property
    have hzy : G.dist z y = 2 :=
      c.dist_eq_two_of_adj (fun hzy ↦ by rw [hzy, h] at hxz; omega) hwz.symm hyw
    have hadj : (G.pointGraph c b).Adj ⟨z, hz⟩ y := pointGraph_adj.2 hzy
    calc (G.pointGraph c b).edist x y
        ≤ (G.pointGraph c b).edist x ⟨z, hz⟩ + (G.pointGraph c b).edist ⟨z, hz⟩ y :=
          (G.pointGraph c b).edist_triangle
      _ ≤ n + 1 := add_le_add (ih (y := ⟨z, hz⟩) hxz (hr.trans (hyw.reachable.trans
          hwz.reachable))) (edist_eq_one_iff_adj.2 hadj).le
      _ = (n + 1 : ℕ) := by norm_cast

/-- Two vertices of the point graph are connected in the point graph exactly when they are
connected in `G`. -/
@[simp]
theorem reachable_pointGraph_iff {x y : {v // c v = b}} :
    (G.pointGraph c b).Reachable x y ↔ G.Reachable (x : V) y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := edist_le_two_mul_edist_pointGraph (c := c) x y
    rw [← h.coe_dist_eq_edist] at hle
    refine edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top ?_ hle)
    exact_mod_cast ENat.natCast_ne_top _
  · obtain ⟨n, hn⟩ := (c.even_dist_iff h).2 (by rw [x.property, y.property])
    refine edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) ?_)
    exact edist_pointGraph_le (by rw [hn]; ring) h

/-- **Extended distances in the point graph.** The extended distance between two vertices of the
point graph is half their extended distance in `G`; both are infinite when the vertices are not
connected. -/
theorem two_mul_edist_pointGraph (x y : {v // c v = b}) :
    2 * (G.pointGraph c b).edist x y = G.edist x y := by
  refine le_antisymm ?_ (edist_le_two_mul_edist_pointGraph x y)
  by_cases hr : G.Reachable (x : V) y
  · obtain ⟨n, hn⟩ := (c.even_dist_iff hr).2 (by rw [x.property, y.property])
    rw [← two_mul] at hn
    rw [← hr.coe_dist_eq_edist, hn, Nat.cast_mul, Nat.cast_ofNat]
    gcongr
    exact edist_pointGraph_le hn hr
  · simp [edist_eq_top_of_not_reachable hr]

/-- **Distances in the point graph.** The distance between two vertices of the point graph is
half their distance in `G`. -/
theorem two_mul_dist_pointGraph (x y : {v // c v = b}) :
    2 * (G.pointGraph c b).dist x y = G.dist x y := by
  simpa [SimpleGraph.dist] using congrArg ENat.toNat (two_mul_edist_pointGraph x y)

/-- The point graph of a connected graph is connected, when it has a vertex. -/
theorem Connected.pointGraph (hG : G.Connected) [Nonempty {v // c v = b}] :
    (G.pointGraph c b).Connected :=
  connected_iff_exists_forall_reachable _ |>.2 ⟨Classical.arbitrary _, fun _ ↦
    reachable_pointGraph_iff.2 (hG.preconnected _ _)⟩

end PointGraphDist

section PointGraphCount

open Finset

variable [Fintype V] {c : G.Coloring Bool} {b : Bool}

/-- Counting the vertices of the point graph at distance `2` from `y` with a property `p` is
counting them in `G`, since the vertices at distance `2` from `y` have the colour of `y`. -/
private theorem card_pointGraph_dist_eq_two_and (y : {v // c v = b}) (p : V → Prop)
    [DecidablePred p] :
    #{z : {v // c v = b} | G.dist y z = 2 ∧ p z} = #{v | G.dist y v = 2 ∧ p v} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype (p := fun v ↦ c v = b)
    (q := fun v ↦ G.dist y v = 2 ∧ p v) fun hv ↦ (c.eq_of_dist_eq_two hv.1).symm.trans y.property)

/-- The common neighbours of two vertices in the point graph are the vertices at distance `2`
from both in `G`. -/
theorem card_commonNeighbors_pointGraph (x y : {v // c v = b}) :
    Fintype.card ((G.pointGraph c b).commonNeighbors x y) =
      #{v | G.dist x v = 2 ∧ G.dist y v = 2} := by
  rw [← Set.toFinset_card, ← card_pointGraph_dist_eq_two_and x fun v ↦ G.dist y v = 2]
  congr 1
  ext z
  simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj, mem_filter, mem_univ,
    true_and]

/-- The degree of a vertex in the point graph is the number of vertices at distance `2` from it
in `G`. -/
theorem degree_pointGraph (x : {v // c v = b}) :
    (G.pointGraph c b).degree x = #{v | G.dist x v = 2} := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simpa using card_pointGraph_dist_eq_two_and x fun _ ↦ True

/-- The neighbours of `y` in the point graph one step closer to `x` are the vertices at
distance `2` from `y` in `G` that are two steps closer to `x`. -/
theorem card_adj_dist_add_one_eq_pointGraph (x y : {v // c v = b}) :
    #{z | (G.pointGraph c b).Adj y z ∧
        (G.pointGraph c b).dist x z + 1 = (G.pointGraph c b).dist x y} =
      #{v | G.dist y v = 2 ∧ G.dist x v + 2 = G.dist x y} := by
  rw [← card_pointGraph_dist_eq_two_and]
  refine congrArg card (filter_congr fun z _ ↦ ?_)
  have h1 := two_mul_dist_pointGraph x z
  have h2 := two_mul_dist_pointGraph x y
  rw [pointGraph_adj]
  omega

/-- The neighbours of `y` in the point graph one step further from `x` are the vertices at
distance `2` from `y` in `G` that are two steps further from `x`. -/
theorem card_adj_dist_eq_add_one_pointGraph (x y : {v // c v = b}) :
    #{z | (G.pointGraph c b).Adj y z ∧
        (G.pointGraph c b).dist x z = (G.pointGraph c b).dist x y + 1} =
      #{v | G.dist y v = 2 ∧ G.dist x v = G.dist x y + 2} := by
  rw [← card_pointGraph_dist_eq_two_and]
  refine congrArg card (filter_congr fun z _ ↦ ?_)
  have h1 := two_mul_dist_pointGraph x z
  have h2 := two_mul_dist_pointGraph x y
  rw [pointGraph_adj]
  omega

end PointGraphCount

namespace IsGeneralizedPolygon

variable {m : ℕ}

/-- A generalized polygon has finite extended diameter. -/
theorem ediam_ne_top (hP : G.IsGeneralizedPolygon m) : G.ediam ≠ ⊤ :=
  ediam_ne_top_of_diam_ne_zero (by rw [hP.diam_eq]; have := hP.two_le; omega)

/-- The distance between two vertices of a generalized `m`-gon is at most `m`. -/
theorem dist_le (hP : G.IsGeneralizedPolygon m) (u v : V) : G.dist u v ≤ m :=
  hP.diam_eq ▸ dist_le_diam hP.ediam_ne_top

/-- A locally finite generalized polygon has finitely many vertices. -/
theorem finite [G.LocallyFinite] (hP : G.IsGeneralizedPolygon m) : Finite V :=
  finite_of_ediam_ne_top hP.ediam_ne_top

/-- The extended girth of a generalized `m`-gon exceeds twice every number less than `m`. -/
theorem two_mul_lt_egirth (hP : G.IsGeneralizedPolygon m) {n : ℕ} (hn : n < m) :
    2 * (n : ℕ∞) < G.egirth := by
  rw [hP.egirth_eq]
  exact_mod_cast (by omega : 2 * n < 2 * m)

/-- Every vertex of a generalized `m`-gon has an opposite vertex, that is, a vertex at
distance `m`. -/
theorem exists_dist_eq (hP : G.IsGeneralizedPolygon m) (x : V) : ∃ y, G.dist x y = m := by
  have hcyc : ¬G.IsAcyclic := by
    rw [← egirth_eq_top, hP.egirth_eq]
    exact ENat.natCast_ne_top _
  obtain ⟨y, hy⟩ := hP.connected.preconnected.exists_egirth_le_two_mul_dist_add_one hcyc x
  rw [hP.egirth_eq] at hy
  have : 2 * m ≤ 2 * G.dist x y + 1 := by exact_mod_cast hy
  have := hP.dist_le x y
  exact ⟨y, by omega⟩

/-- A generalized polygon has vertices of both colours. -/
theorem exists_apply_eq (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool) (b : Bool) :
    ∃ v, c v = b := by
  obtain ⟨x⟩ := hP.connected.nonempty
  obtain ⟨y, hy⟩ := hP.exists_dist_eq x
  obtain ⟨u, hu, -⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := y)
    (by have := hP.two_le; omega)
  have := c.valid hu
  by_cases hyb : c y = b
  · exact ⟨y, hyb⟩
  · exact ⟨u, by cases b <;> cases hcu : c u <;> cases hcy : c y <;> simp_all⟩

/-- Both order parameters of a generalized polygon are positive. -/
theorem one_le_order [G.LocallyFinite] {c : G.Coloring Bool} {s t : ℕ}
    (hP : G.IsGeneralizedPolygon m) (hc : G.HasOrder c s t) : 1 ≤ s ∧ 1 ≤ t := by
  classical
  have hdeg (b : Bool) : ∃ u, c u = b ∧ 2 ≤ G.degree u := by
    obtain ⟨v, hv⟩ := hP.exists_apply_eq c (!b)
    obtain ⟨x, hx⟩ := hP.exists_dist_eq v
    rw [dist_comm] at hx
    have := hP.two_le
    obtain ⟨u, huv, hu⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := v) (by omega)
    obtain ⟨w, hwu, hw⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := u) (by omega)
    have hne : v ≠ w := by rintro rfl; omega
    refine ⟨u, ?_, ?_⟩
    · have h := c.valid huv
      cases b <;> simpa [hv] using h
    · rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne]
      exact Finset.card_le_card (by simp [Finset.insert_subset_iff, huv, hwu.symm])
  obtain ⟨u, hu, hs⟩ := hdeg true
  obtain ⟨v, hv, ht⟩ := hdeg false
  rw [hc.degree_of_true hu] at hs
  rw [hc.degree_of_false hv] at ht
  omega

/-- The point graph and the line graph of a generalized `m`-gon have diameter `⌊m/2⌋`. -/
theorem diam_pointGraph (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool) (b : Bool) :
    (G.pointGraph c b).diam = m / 2 := by
  obtain ⟨x, hx⟩ := hP.exists_apply_eq c b
  have : Nonempty {v // c v = b} := ⟨⟨x, hx⟩⟩
  have hconn := hP.connected.pointGraph (c := c) (b := b)
  have hle (u v : {v // c v = b}) : (G.pointGraph c b).dist u v ≤ m / 2 := by
    have := two_mul_dist_pointGraph u v
    have := hP.dist_le u v
    omega
  have hfin : (G.pointGraph c b).ediam ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top (m / 2)) (ediam_le_of_edist_le fun u v ↦ ?_)
    rw [← (hconn.preconnected u v).coe_dist_eq_edist]
    exact_mod_cast hle u v
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := (G.pointGraph c b).exists_dist_eq_diam
    exact huv ▸ hle u v
  -- a vertex of colour `b` at distance `2 ⌊m/2⌋` from `x`: opposite `x`, or next to it
  obtain ⟨y, hy⟩ := hP.exists_dist_eq x
  obtain ⟨z, hz, hxz⟩ : ∃ z, c z = b ∧ G.dist x z = 2 * (m / 2) := by
    have hr := hP.connected.preconnected
    rcases Nat.even_or_odd m with hm | ⟨k, hk⟩
    · refine ⟨y, (c.eq_of_even_dist (hr x y) (hy ▸ hm)).symm.trans hx, ?_⟩
      obtain ⟨k, hk⟩ := hm
      omega
    · obtain ⟨u, -, hxu⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := y)
        (by have := hP.two_le; omega)
      have hxu' : G.dist x u = 2 * (m / 2) := by omega
      refine ⟨u, (c.eq_of_even_dist (hr x u) (by rw [hxu']; exact even_two_mul _)).symm.trans hx,
        hxu'⟩
  have h := two_mul_dist_pointGraph (c := c) ⟨x, hx⟩ ⟨z, hz⟩
  have := dist_le_diam hfin (u := ⟨x, hx⟩) (v := ⟨z, hz⟩)
  simp only at h
  omega

/-- The point graph and the line graph of a generalized `m`-gon have two vertices at distance `i`
for every `2i ≤ m`. -/
theorem exists_dist_pointGraph_eq (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool)
    (b : Bool) {i : ℕ} (hi : 2 * i ≤ m) :
    ∃ x y : {v // c v = b}, (G.pointGraph c b).dist x y = i := by
  obtain ⟨x, hx⟩ := hP.exists_apply_eq c b
  have : Nonempty {v // c v = b} := ⟨⟨x, hx⟩⟩
  exact exists_dist_eq_of_le_diam (by rw [hP.diam_pointGraph]; omega)

section Count

open Finset

variable [Fintype V] [DecidableRel G.Adj]

/-- In a generalized `m`-gon with `m ≥ 3`, the vertices at distance `2` from `y` with a property
`p` that `y` lacks split along the neighbours of `y`, since two vertices at distance `2` have a
unique common neighbour. Only the neighbours with a property `q` contribute, when `p z` forces `q`
on the common neighbour of `y` and `z`. -/
theorem card_dist_eq_two_and (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m) (y : V)
    (p q : V → Prop) [DecidablePred p] [DecidablePred q] (hy : ¬p y)
    (hpq : ∀ L z, G.Adj y L → G.Adj L z → p z → q L) :
    #{z | G.dist y z = 2 ∧ p z} = ∑ L with G.Adj y L ∧ q L, #{z | G.Adj L z ∧ p z} := by
  classical
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hP.colorable.some
  have hyz {L z : V} (hL : G.Adj y L) (hz : G.Adj L z) (hp : p z) : G.dist y z = 2 :=
    c.dist_eq_two_of_adj (fun h ↦ hy (h ▸ hp)) hL hz.symm
  rw [← card_biUnion]
  · congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hz, hp⟩
      obtain ⟨L, hyL, hzL⟩ := exists_adj_of_dist_eq_two hz
      exact ⟨L, ⟨hyL, hpq L z hyL hzL.symm hp⟩, hzL.symm, hp⟩
    · rintro ⟨L, ⟨hyL, -⟩, hLz, hp⟩
      exact ⟨hyz hyL hLz hp, hp⟩
  · intro L hL L' hL' hne
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hL hL'
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    simp only [mem_filter, mem_univ, true_and] at hz hz'
    have h2 := hyz hL.1 hz.1 hz.2
    refine hne (eq_of_adj_of_dist_add_one_eq (x := y) hz.1 hz'.1
      (by rw [dist_eq_one_iff_adj.2 hL.1, h2]) (by rw [dist_eq_one_iff_adj.2 hL'.1, h2]) ?_)
    rw [h2]
    exact hP.two_mul_lt_egirth (by omega)

end Count

end IsGeneralizedPolygon

end SimpleGraph
