/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Order
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.StronglyRegular
import TauCeti.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Point graphs of generalized polygons are distance-regular

In a generalized `m`-gon a vertex `y` at distance `0 < j < m` from `x` has exactly one neighbour
one step closer to `x`, because the girth is `2m`, and all its other neighbours are one step
further away, because the graph is bipartite; a vertex opposite `x` has all its neighbours one
step closer. So a regular generalized polygon, such as one of order `(s, s)`, is distance-regular,
and for `m ≥ 3` the vertices at distance `2` from `y` split along the lines through `y`, which
turns these counts into those of the point graph. The point graph and the line graph of a
generalized `m`-gon with an order, in particular of a thick one, are distance-regular of diameter
`⌊m/2⌋`. For order `(s, t)` and `m ≥ 3` the point graph has `b_0 = s(t + 1)`, `b_i = st` for
`0 < i < ⌊m/2⌋`, `c_i = 1` for `0 < 2i < m`, and `c_(m/2) = t + 1` for even `m`. These numbers
are the input to the Feit–Higman theorem, through Biggs's multiplicity formula.

## Main results

* `SimpleGraph.IsGeneralizedPolygon.card_adj_dist_add_one_eq_ite`,
  `SimpleGraph.IsGeneralizedPolygon.card_adj_dist_eq_add_one_eq_ite`: the numbers of neighbours
  of `y` one step closer to and one step further from `x`, in terms of `dist x y` and the degree
  of `y`.
* `SimpleGraph.IsGeneralizedPolygon.isDistanceRegular`: a regular generalized polygon, such as one
  of order `(s, s)`, is distance-regular.
* `SimpleGraph.IsGeneralizedPolygon.diam_pointGraph`: the point graph and the line graph of a
  generalized `m`-gon have diameter `⌊m/2⌋`.
* `SimpleGraph.IsGeneralizedPolygon.isDistanceRegular_pointGraph_of_hasOrder`,
  `SimpleGraph.IsGeneralizedPolygon.isDistanceRegular_pointGraph`: the point graph and the line
  graph of a generalized polygon with an order, or of a thick one, are distance-regular.
* `SimpleGraph.IsGeneralizedPolygon.intersectionB_pointGraph`,
  `SimpleGraph.IsGeneralizedPolygon.intersectionC_pointGraph`: the intersection numbers of the
  point graph of a generalized `m`-gon of order `(s, t)`, `m ≥ 3`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §12.9, p. 182.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Lemma 5.6.9, p. 87.
-/

public section

open Finset

namespace SimpleGraph.IsGeneralizedPolygon

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}

/-- In a generalized `2`-gon, any two distinct vertices of the same colour are at distance `2`, so
the point graph and the line graph are complete. -/
private lemma pointGraph_eq_top (hP : G.IsGeneralizedPolygon 2) (c : G.Coloring Bool)
    (b : Bool) : G.pointGraph c b = ⊤ := by
  ext x y
  rw [pointGraph_adj, top_adj]
  refine ⟨fun h hxy ↦ by simp [hxy] at h, fun hxy ↦ ?_⟩
  have hr := hP.connected.preconnected (x : V) y
  have heven := (c.even_dist_iff hr).2 (by rw [x.property, y.property])
  have h0 : G.dist x y ≠ 0 := fun h ↦ hxy (Subtype.ext (hr.dist_eq_zero_iff.1 h))
  have := hP.dist_le x y
  rw [Nat.even_iff] at heven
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

/-- The point graph of a generalized `m`-gon has two vertices at distance `i` for every
`2i ≤ m`. -/
private lemma exists_dist_pointGraph_eq (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool)
    (b : Bool) {i : ℕ} (hi : 2 * i ≤ m) :
    ∃ x y : {v // c v = b}, (G.pointGraph c b).dist x y = i := by
  obtain ⟨x, hx⟩ := hP.exists_apply_eq c b
  have : Nonempty {v // c v = b} := ⟨⟨x, hx⟩⟩
  exact exists_dist_eq_of_le_diam (by rw [hP.diam_pointGraph]; omega)

section Count

variable [Fintype V] [DecidableRel G.Adj]

/-- In a generalized `m`-gon, a vertex `y` at distance `0 < j < m` from `x` has exactly one
neighbour one step closer to `x`, and a vertex opposite `x` has all its neighbours one step
closer. -/
theorem card_adj_dist_add_one_eq_ite (hP : G.IsGeneralizedPolygon m) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} =
      if G.dist x y = 0 then 0 else if G.dist x y < m then 1 else G.degree y := by
  split_ifs with h0 hm
  · simp [h0]
  · obtain ⟨u, hu, hdu⟩ := exists_adj_dist_add_one_eq h0
    refine card_eq_one.2 ⟨u, ?_⟩
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hz ↦ ?_, by rintro rfl; exact ⟨hu.symm, hdu⟩⟩
    exact eq_of_adj_of_dist_add_one_eq hz.1.symm hu hz.2 hdu (hP.two_mul_lt_egirth hm)
  · have hxy : G.dist x y = m := le_antisymm (hP.dist_le x y) (not_lt.1 hm)
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    refine congrArg card (filter_congr fun z _ ↦ and_iff_left_of_imp fun h ↦ ?_)
    rw [hxy]
    exact hP.dist_add_one_eq_of_adj hxy h

/-- In a generalized `m`-gon, a vertex `y` at distance `0 < j < m` from `x` has all but one of
its neighbours one step further from `x`, and a vertex opposite `x` has none. -/
theorem card_adj_dist_eq_add_one_eq_ite (hP : G.IsGeneralizedPolygon m) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} =
      if G.dist x y = 0 then G.degree y else if G.dist x y < m then G.degree y - 1 else 0 := by
  have h := card_adj_dist_add_card_add_card_eq_degree (G := G) x y
  have ha : #{z | G.Adj y z ∧ G.dist x z = G.dist x y} = 0 :=
    card_eq_zero.2 <| filter_eq_empty_iff.2 fun z _ hz ↦
      hP.colorable.dist_ne_of_adj hz.1 (hP.connected.preconnected x y) hz.2.symm
  rw [hP.card_adj_dist_add_one_eq_ite, ha] at h
  split_ifs at h ⊢ <;> omega

/-- **Regular generalized polygons are distance-regular.** This applies to a generalized polygon of
order `(s, s)`, which is `(s + 1)`-regular (`SimpleGraph.HasOrder.isRegularOfDegree`). -/
theorem isDistanceRegular (hP : G.IsGeneralizedPolygon m) {k : ℕ} (hG : G.IsRegularOfDegree k) :
    G.IsDistanceRegular := by
  refine (isDistanceRegular_def G).2 ⟨hP.connected, fun x y x' y' h ↦ ?_⟩
  rw [hP.card_adj_dist_add_one_eq_ite, hP.card_adj_dist_add_one_eq_ite,
    hP.card_adj_dist_eq_add_one_eq_ite, hP.card_adj_dist_eq_add_one_eq_ite, hG.degree_eq,
    hG.degree_eq, h]
  exact ⟨rfl, rfl⟩

/-! ### Counting at distance `2` -/

/-- In a generalized `m`-gon with `m ≥ 3`, the vertices at distance `2` from `y` split along the
neighbours of `y`, since two vertices at distance `2` have a unique common neighbour. -/
private lemma card_dist_eq_two_and [DecidableEq V] (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    (y : V) (p : V → Prop) [DecidablePred p] :
    #{z | G.dist y z = 2 ∧ p z} = ∑ L ∈ G.neighborFinset y, #{z | G.Adj L z ∧ z ≠ y ∧ p z} := by
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hP.colorable.some
  rw [← card_biUnion]
  · congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_neighborFinset]
    constructor
    · rintro ⟨hz, hp⟩
      obtain ⟨L, hyL, hzL⟩ := exists_adj_of_dist_eq_two hz
      exact ⟨L, hyL, hzL.symm, fun h ↦ by simp [h] at hz, hp⟩
    · rintro ⟨L, hyL, hLz, hzy, hp⟩
      exact ⟨c.dist_eq_two_of_adj (Ne.symm hzy) hyL hLz.symm, hp⟩
  · intro L hL L' hL' hne
    simp only [coe_neighborFinset, mem_neighborSet] at hL hL'
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    simp only [mem_filter, mem_univ, true_and] at hz hz'
    have hyz := c.dist_eq_two_of_adj (Ne.symm hz.2.1) hL hz.1.symm
    refine hne (eq_of_adj_of_dist_add_one_eq (x := y) hz.1 hz'.1
      (by rw [dist_eq_one_iff_adj.2 hL, hyz]) (by rw [dist_eq_one_iff_adj.2 hL', hyz]) ?_)
    rw [hyz]
    exact hP.two_mul_lt_egirth (by omega)

/-- In a generalized `m`-gon with `m ≥ 3`, the vertices at distance `2` from `y` that are two
steps closer to `x` correspond to the neighbours of `y` one step closer to `x`. -/
private lemma card_dist_eq_two_dist_add_two_eq (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    (hxy : G.dist x y ≠ 1) :
    #{z | G.dist y z = 2 ∧ G.dist x z + 2 = G.dist x y} =
      #{L | G.Adj y L ∧ G.dist x L + 1 = G.dist x y} := by
  classical
  have hset : ({L | G.Adj y L ∧ G.dist x L + 1 = G.dist x y} : Finset V) =
      {L ∈ G.neighborFinset y | G.dist x L + 1 = G.dist x y} := by
    ext
    simp
  rw [hP.card_dist_eq_two_and hm, hset, card_filter]
  refine sum_congr rfl fun L hL ↦ ?_
  rw [mem_neighborFinset] at hL
  split_ifs with hL'
  · have hcount := hP.card_adj_dist_add_one_eq_ite x L
    have h0 : G.dist x L ≠ 0 := by omega
    have hlt : G.dist x L < m := by have := hP.dist_le x y; omega
    simp only [h0, hlt, ite_false, ite_true] at hcount
    rw [← hcount]
    refine congrArg card (filter_congr fun z _ ↦ ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, ?_, ?_⟩⟩)
    · rintro rfl
      omega
    · omega
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ ?_)
    have h1 := hL.diff_dist_adj (u := x)
    have h2 := hz.1.diff_dist_adj (u := x)
    omega

/-- In a generalized `m`-gon with `m ≥ 3`, the vertices at distance `2` from `y` that are two
steps further from `x` are the neighbours, one step further from `x`, of the neighbours of `y`
one step further from `x`. -/
private lemma card_dist_eq_two_dist_eq_add_two (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    (x y : V) :
    #{z | G.dist y z = 2 ∧ G.dist x z = G.dist x y + 2} =
      ∑ L ∈ {L | G.Adj y L ∧ G.dist x L = G.dist x y + 1},
        #{z | G.Adj L z ∧ G.dist x z = G.dist x L + 1} := by
  classical
  have hset : ({L | G.Adj y L ∧ G.dist x L = G.dist x y + 1} : Finset V) =
      {L ∈ G.neighborFinset y | G.dist x L = G.dist x y + 1} := by
    ext
    simp
  rw [hP.card_dist_eq_two_and hm, hset, sum_filter]
  refine sum_congr rfl fun L hL ↦ ?_
  rw [mem_neighborFinset] at hL
  split_ifs with hL'
  · refine congrArg card (filter_congr fun z _ ↦ ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, ?_, ?_⟩⟩)
    · rintro rfl
      omega
    · omega
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ ?_)
    have h1 := hL.diff_dist_adj (u := x)
    have h2 := hz.1.diff_dist_adj (u := x)
    omega

/-- In a generalized `m`-gon with `m ≥ 3`, for `x` and `y` of the same colour, the number of
vertices at distance `2` from `y` two steps closer to `x`. -/
private lemma card_dist_eq_two_dist_add_two_eq_ite (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    {c : G.Coloring Bool} (hxy : c x = c y) :
    #{z | G.dist y z = 2 ∧ G.dist x z + 2 = G.dist x y} =
      if G.dist x y = 0 then 0 else if G.dist x y < m then 1 else G.degree y := by
  rw [hP.card_dist_eq_two_dist_add_two_eq hm fun h ↦ c.valid (dist_eq_one_iff_adj.1 h) hxy,
    hP.card_adj_dist_add_one_eq_ite]

/-- In a generalized `m`-gon with `m ≥ 3` in which the neighbours of `y` have degree `q + 1`, the
number of vertices at distance `2` from `y` two steps further from `x`. -/
private lemma card_dist_eq_two_dist_eq_add_two_eq_ite (hP : G.IsGeneralizedPolygon m)
    (hm : 3 ≤ m) {q : ℕ} (hq : ∀ L, G.Adj y L → G.degree L = q + 1) :
    #{z | G.dist y z = 2 ∧ G.dist x z = G.dist x y + 2} =
      (if G.dist x y = 0 then G.degree y else if G.dist x y < m then G.degree y - 1 else 0) *
        if G.dist x y + 1 < m then q else 0 := by
  rw [hP.card_dist_eq_two_dist_eq_add_two hm, ← hP.card_adj_dist_eq_add_one_eq_ite x y,
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun L hL ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hL
  rw [hP.card_adj_dist_eq_add_one_eq_ite, hL.2, hq L hL.1]
  simp

/-! ### The point graph -/

/-- **Point graphs are distance-regular.** The point graph and the line graph of a generalized
polygon of order `(s, t)` are distance-regular. -/
theorem isDistanceRegular_pointGraph_of_hasOrder (hP : G.IsGeneralizedPolygon m)
    {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) (b : Bool) :
    (G.pointGraph c b).IsDistanceRegular := by
  obtain ⟨x, hx⟩ := hP.exists_apply_eq c b
  have : Nonempty {v // c v = b} := ⟨⟨x, hx⟩⟩
  have hconn := hP.connected.pointGraph (c := c) (b := b)
  obtain hm | hm : m = 2 ∨ 3 ≤ m := by have := hP.two_le; omega
  · subst hm
    classical
    have h := (IsSRGWith.top (V := {v // c v = b}) (μ := 0)).isDistanceRegular connected_top
    convert h
    exact pointGraph_eq_top hP c b
  -- the vertices of colour `b` have degree `r + 1`, the others `q + 1`
  obtain ⟨r, q, hr, hq⟩ : ∃ r q : ℕ, (∀ v, c v = b → G.degree v = r + 1) ∧
      ∀ v, c v ≠ b → G.degree v = q + 1 := by
    refine ⟨if b then s else t, if b then t else s, fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;>
      rw [hasOrder_iff.1 hc v] <;> cases b <;> cases h : c v <;> simp_all
  refine (isDistanceRegular_def _).2 ⟨hconn, fun x y x' y' h ↦ ?_⟩
  have hd : G.dist x y = G.dist x' y' := by
    rw [← two_mul_dist_pointGraph, ← two_mul_dist_pointGraph, h]
  have hq' (y : {v // c v = b}) (L : V) (hL : G.Adj y L) : G.degree L = q + 1 :=
    hq L fun h ↦ c.valid hL (y.property.trans h.symm)
  rw [card_adj_dist_add_one_eq_pointGraph, card_adj_dist_add_one_eq_pointGraph,
    card_adj_dist_eq_add_one_pointGraph, card_adj_dist_eq_add_one_pointGraph,
    hP.card_dist_eq_two_dist_add_two_eq_ite hm (x.property.trans y.property.symm),
    hP.card_dist_eq_two_dist_add_two_eq_ite hm (x'.property.trans y'.property.symm),
    hP.card_dist_eq_two_dist_eq_add_two_eq_ite hm (hq' y),
    hP.card_dist_eq_two_dist_eq_add_two_eq_ite hm (hq' y'), hr y y.property,
    hr y' y'.property, hd]
  exact ⟨rfl, rfl⟩

/-- **Point graphs are distance-regular.** For a thick generalized `m`-gon, the point graph and
the line graph are distance-regular of diameter `⌊m/2⌋`. -/
theorem isDistanceRegular_pointGraph (hP : G.IsGeneralizedPolygon m) (hT : G.IsThick)
    (c : G.Coloring Bool) (b : Bool) :
    (G.pointGraph c b).IsDistanceRegular ∧ (G.pointGraph c b).diam = m / 2 := by
  obtain ⟨s, t, hc, -⟩ := hP.exists_hasOrder hT c
  exact ⟨hP.isDistanceRegular_pointGraph_of_hasOrder hc b, hP.diam_pointGraph c b⟩

/-- The intersection numbers `c_i` of the point graph of a generalized `m`-gon of order `(s, t)`,
`m ≥ 3`: `c_0 = 0`, `c_i = 1` for `0 < 2i < m`, and `c_(m/2) = t + 1` for even `m`. -/
theorem intersectionC_pointGraph (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) {i : ℕ} (hi : 2 * i ≤ m) :
    (G.pointGraph c false).intersectionC i =
      if i = 0 then 0 else if 2 * i < m then 1 else t + 1 := by
  obtain ⟨x, y, hxy⟩ := hP.exists_dist_pointGraph_eq c false hi
  have hdr := hP.isDistanceRegular_pointGraph_of_hasOrder hc false
  rw [← hxy, ← hdr.card_adj_dist_eq_sub_one_eq_intersectionC,
    ← card_adj_dist_add_one_eq_card_sub_one (hdr.connected.preconnected x y),
    card_adj_dist_add_one_eq_pointGraph,
    hP.card_dist_eq_two_dist_add_two_eq_ite hm (x.property.trans y.property.symm),
    hc.degree_of_false y.property, ← two_mul_dist_pointGraph, hxy]
  split_ifs <;> omega

/-- The intersection numbers `b_i` of the point graph of a generalized `m`-gon of order `(s, t)`,
`m ≥ 3`: `b_0 = s(t + 1)`, `b_i = st` for `0 < i < ⌊m/2⌋`, and `b_i = 0` for `i ≥ ⌊m/2⌋`. -/
theorem intersectionB_pointGraph (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) (i : ℕ) :
    (G.pointGraph c false).intersectionB i =
      if i = 0 then s * (t + 1) else if 2 * i + 1 < m then s * t else 0 := by
  have hdr := hP.isDistanceRegular_pointGraph_of_hasOrder hc false
  rcases lt_or_ge m (2 * i) with hi | hi
  · -- beyond the diameter both sides vanish
    rw [intersectionB_eq_zero hdr.ediam_ne_top (by rw [hP.diam_pointGraph]; omega)]
    split_ifs <;> omega
  obtain ⟨x, y, hxy⟩ := hP.exists_dist_pointGraph_eq c false hi
  have hq (L : V) (hL : G.Adj y L) : G.degree L = s + 1 := by
    have h := c.valid hL
    rw [y.property] at h
    exact hc.degree_of_true (by cases hcL : c L <;> simp_all)
  rw [← hxy, ← hdr.card_adj_dist_eq_add_one_eq_intersectionB,
    card_adj_dist_eq_add_one_pointGraph, hP.card_dist_eq_two_dist_eq_add_two_eq_ite hm hq,
    hc.degree_of_false y.property, ← two_mul_dist_pointGraph, hxy]
  split_ifs <;> first | omega | simp [mul_comm]

end Count

end SimpleGraph.IsGeneralizedPolygon
