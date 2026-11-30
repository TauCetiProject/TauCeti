/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Logic.Equiv.Bool

import Mathlib.Tactic.Ring

/-!
# Generalized polygons, their orders, and generalized quadrangles

A **generalized `m`-gon** (`m ≥ 2`) is a connected bipartite simple graph of diameter `m` and
extended girth `2m`. In such a graph, any two paths between the same endpoints whose lengths sum
to less than `2m` must coincide, and distances between vertices parity-match a two-colouring.

A generalized polygon is **thick** if every vertex has degree at least `3`, and has **order
`(s, t)`** with respect to a `Bool`-colouring `c` (viewing vertices of colour `false` as points
and vertices of colour `true` as lines) if every line has degree `s + 1` and every point has
degree `t + 1`. The **point graph** (or **line graph**) joins distinct vertices of one colour at
graph distance `2`.

## Main definitions

* `SimpleGraph.IsGeneralizedPolygon G m`: a connected `2`-colourable graph with `2 ≤ m`,
  diameter `m`, and extended girth `2m`.
* `SimpleGraph.IsThick G`: every vertex has degree at least `3`.
* `SimpleGraph.HasOrder G c s t`: lines (`c v = true`) have degree `s + 1` and points
  (`c v = false`) have degree `t + 1`.
* `SimpleGraph.pointGraph G c b`: the graph on `{v // c v = b}` joining vertices at distance `2`.

## Main results

* `SimpleGraph.IsGeneralizedPolygon.exists_hasOrder`: every thick generalized `m`-gon has an
  order `(s, t)` for any `Bool`-colouring, with `s = t` when `m` is odd.
* `SimpleGraph.IsGeneralizedPolygon.isSRGWith_pointGraph`: the point graph of a finite generalized
  quadrangle (`m = 4`) of order `(s, t)` is strongly regular with parameters
  `((s + 1) * (s * t + 1), s * (t + 1), s - 1, t + 1)`.
* `SimpleGraph.completeBipartiteGraph_isGeneralizedPolygon`: complete bipartite graphs with at
  least two vertices on each side are generalized `2`-gons.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  §9.6, pp. 129–131 (Proposition 9.6.1 and Theorem 9.6.2).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §5.6, p. 84 and §10.8, Lemma 10.8.1, p. 235.
-/

public section

open Finset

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

section OrderAndPointGraph

variable [∀ v, Fintype (G.neighborSet v)]

/-- A locally finite graph is **thick** when every vertex has degree at least `3`. -/
def IsThick : Prop := ∀ v, 3 ≤ G.degree v

/-- A `Bool`-colouring has **order `(s, t)`** when lines (colour `true`) have degree `s + 1` and
points (colour `false`) have degree `t + 1`. -/
def HasOrder (c : G.Coloring Bool) (s t : ℕ) : Prop :=
  ∀ v, G.degree v = if c v then s + 1 else t + 1

end OrderAndPointGraph

/-- The **point graph** (`b = false`) or **line graph** (`b = true`): the vertices of one colour,
adjacent when at distance `2` in `G`. -/
noncomputable def pointGraph (c : G.Coloring Bool) (b : Bool) : SimpleGraph {v // c v = b} :=
  SimpleGraph.fromRel fun x y ↦ G.dist x y = 2

/-- Adjacency in a point graph is decidable when vertex equality is decidable. -/
noncomputable instance instDecidableRelPointGraph [DecidableEq V] (c : G.Coloring Bool)
    (b : Bool) : DecidableRel (G.pointGraph c b).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (G.dist x y = 2 ∨ G.dist y x = 2)))

variable {G}

/-- Two vertices of the same colour are adjacent in the point graph iff their distance in `G` is
`2`. -/
@[simp]
theorem pointGraph_adj (c : G.Coloring Bool) (b : Bool) {x y : {v // c v = b}} :
    (G.pointGraph c b).Adj x y ↔ G.dist x.val y.val = 2 := by
  simp only [pointGraph, fromRel_adj, dist_comm, or_self, and_iff_right_iff_imp]
  rintro h rfl
  simp at h

/-- Exchanging `false` and `true` in a `Bool`-colouring yields an isomorphic point graph for the
complementary colour. -/
noncomputable def pointGraphBoolNotIso (c : G.Coloring Bool) (b : Bool) :
    G.pointGraph (G.recolorOfEquiv Equiv.boolNot c) (!b) ≃g G.pointGraph c b where
  toFun x := ⟨x.val, by simpa using x.property⟩
  invFun x := ⟨x.val, by simp [x.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    simp only [pointGraph_adj]
    rfl

/-- Evaluation of `pointGraphBoolNotIso` preserves the underlying vertex. -/
theorem pointGraphBoolNotIso_apply (c : G.Coloring Bool) (b : Bool)
    (x : {v // G.recolorOfEquiv Equiv.boolNot c v = !b}) :
    (pointGraphBoolNotIso c b x).val = x.val := by
  simp only [pointGraphBoolNotIso]
  rfl

/-- Evaluation of `(pointGraphBoolNotIso c b).symm` preserves the underlying vertex. -/
theorem pointGraphBoolNotIso_symm_apply (c : G.Coloring Bool) (b : Bool) (x : {v // c v = b}) :
    ((pointGraphBoolNotIso c b).symm x).val = x.val := by
  simp only [pointGraphBoolNotIso]
  rfl

/-- Every vertex in a thick graph has degree at least `3`. -/
theorem IsThick.three_le_degree [∀ v, Fintype (G.neighborSet v)] (hT : G.IsThick) (v : V) :
    3 ≤ G.degree v :=
  hT v

/-- A vertex of colour `true` in a colouring of order `(s, t)` has degree `s + 1`. -/
theorem HasOrder.degree_eq_of_true [∀ v, Fintype (G.neighborSet v)] {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) {v : V} (hv : c v = true) : G.degree v = s + 1 := by
  simpa [hv] using hc v

/-- A vertex of colour `false` in a colouring of order `(s, t)` has degree `t + 1`. -/
theorem HasOrder.degree_eq_of_false [∀ v, Fintype (G.neighborSet v)] {c : G.Coloring Bool}
    {s t : ℕ} (hc : G.HasOrder c s t) {v : V} (hv : c v = false) : G.degree v = t + 1 := by
  simpa [hv] using hc v

/-- Exchanging the two colours of a `Bool`-colouring of order `(s, t)` gives order `(t, s)`. -/
theorem HasOrder.recolorOfEquiv_boolNot [∀ v, Fintype (G.neighborSet v)] {c : G.Coloring Bool}
    {s t : ℕ} (hc : G.HasOrder c s t) :
    G.HasOrder (G.recolorOfEquiv Equiv.boolNot c) t s := by
  intro v
  cases hv : c v <;> simp [hc v, hv]

/-- A graph of order `(s, s)` is `(s + 1)`-regular. -/
theorem HasOrder.isRegularOfDegree [∀ v, Fintype (G.neighborSet v)] {c : G.Coloring Bool}
    {s : ℕ} (hc : G.HasOrder c s s) : G.IsRegularOfDegree (s + 1) := by
  intro v
  cases hv : c v <;> simp [hc v, hv]

/-- A graph of order `(s, t)` with `2 ≤ s` and `2 ≤ t` is thick. -/
theorem HasOrder.isThick [∀ v, Fintype (G.neighborSet v)] {c : G.Coloring Bool} {s t : ℕ}
    (hc : G.HasOrder c s t) (hs : 2 ≤ s) (ht : 2 ≤ t) : G.IsThick := by
  intro v
  cases hv : c v <;> simp [hc v, hv] <;> omega

namespace IsGeneralizedPolygon

variable {m : ℕ}

/-- A generalized `m`-gon (`m ≥ 2`) has at least two vertices. -/
theorem nontrivial (hP : G.IsGeneralizedPolygon m) : Nontrivial V := by
  refine G.nontrivial_of_diam_ne_zero ?_
  rw [hP.diam_eq]
  have := hP.two_le
  omega

/-- A generalized `m`-gon is nonempty. -/
theorem nonempty (hP : G.IsGeneralizedPolygon m) : Nonempty V :=
  hP.nontrivial.to_nonempty

/-- The extended diameter of a generalized `m`-gon is finite. -/
theorem ediam_ne_top (hP : G.IsGeneralizedPolygon m) : G.ediam ≠ ⊤ := by
  refine ediam_ne_top_of_diam_ne_zero ?_
  rw [hP.diam_eq]
  have := hP.two_le
  omega

/-- The extended diameter of a generalized `m`-gon is `m`. -/
theorem ediam_eq (hP : G.IsGeneralizedPolygon m) : G.ediam = m := by
  rw [← natCast_diam_eq_ediam_iff.mpr hP.ediam_ne_top, hP.diam_eq]

/-- Every pair of vertices in a generalized `m`-gon is at distance at most `m`. -/
theorem dist_le (hP : G.IsGeneralizedPolygon m) (u v : V) : G.dist u v ≤ m :=
  hP.diam_eq ▸ dist_le_diam hP.ediam_ne_top

/-- A generalized `m`-gon admits a `Bool`-colouring. -/
theorem nonempty_coloring_bool (hP : G.IsGeneralizedPolygon m) : Nonempty (G.Coloring Bool) :=
  ⟨G.recolorOfEquiv finTwoEquiv hP.colorable.some⟩

/-- Every colour `b : Bool` is attained in a `Bool`-colouring of a generalized `m`-gon. -/
theorem exists_color_eq (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool) (b : Bool) :
    ∃ v, c v = b := by
  have _ : Nontrivial V := hP.nontrivial
  obtain ⟨u, w, hne⟩ := exists_pair_ne V
  obtain ⟨p, _⟩ := hP.connected.exists_walk_length_eq_dist u w
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ v _ huv _ =>
    have hc_ne : c u ≠ c v := c.valid huv
    cases b with
    | false =>
      cases hu : c u
      · exact ⟨u, hu⟩
      · exact ⟨v, by cases hv : c v <;> simp_all⟩
    | true =>
      cases hu : c u
      · exact ⟨v, by cases hv : c v <;> simp_all⟩
      · exact ⟨u, hu⟩

/-- In a generalized `m`-gon, two vertices have the same colour under a `Bool`-colouring iff
their distance is even. -/
theorem even_dist_iff (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool) {u v : V} :
    Even (G.dist u v) ↔ c u = c v := by
  obtain ⟨p, hp⟩ := hP.connected.exists_walk_length_eq_dist u v
  simpa [hp] using c.even_length_iff_congr p

/-- In a generalized `m`-gon, two vertices have different colours under a `Bool`-colouring iff
their distance is odd. -/
theorem odd_dist_iff (hP : G.IsGeneralizedPolygon m) (c : G.Coloring Bool) {u v : V} :
    Odd (G.dist u v) ↔ c u ≠ c v := by
  rw [← Nat.not_even_iff_odd, hP.even_dist_iff c]

/-- Adjacent vertices in a generalized `m`-gon cannot be equidistant from any vertex. -/
theorem dist_ne_of_adj (hP : G.IsGeneralizedPolygon m) (u : V) {v w : V} (hadj : G.Adj v w) :
    G.dist u w ≠ G.dist u v := by
  obtain ⟨c⟩ := hP.nonempty_coloring_bool
  intro heq
  have h1 := hP.even_dist_iff c (u := u) (v := v)
  have h2 := hP.even_dist_iff c (u := u) (v := w)
  have hc := c.valid hadj
  rw [heq] at h2
  have hcvw : c v = c w := by
    by_cases hev : Even (G.dist u v)
    · exact (h1.mp hev).symm.trans (h2.mp hev)
    · have _ : c u ≠ c v := mt h1.mpr hev
      have _ : c u ≠ c w := mt h2.mpr hev
      cases hcu : c u <;> cases hcv : c v <;> cases hcw : c w <;> simp_all
  exact hc hcvw

/-- In a generalized `m`-gon, distinct vertices with a common neighbour are at distance `2`. -/
theorem dist_eq_two_of_adj_adj (hP : G.IsGeneralizedPolygon m) {x l y : V} (hxl : G.Adj x l)
    (hly : G.Adj l y) (hne : x ≠ y) : G.dist x y = 2 := by
  obtain ⟨c⟩ := hP.nonempty_coloring_bool
  have hle : G.dist x y ≤ 2 := SimpleGraph.dist_le (Walk.cons hxl (Walk.cons hly Walk.nil))
  have hcol : c x = c y := by
    have h1 := c.valid hxl
    have h2 := c.valid hly
    cases cx : c x <;> cases cl : c l <;> cases cy : c y <;> simp_all
  have hev : Even (G.dist x y) := (hP.even_dist_iff c).mpr hcol
  have hpos : 0 < G.dist x y := hP.connected.pos_dist_of_ne hne
  obtain ⟨k, hk⟩ := hev
  omega

/-- In a generalized `m`-gon, any two paths with the same endpoints whose lengths sum to less than
`2m` coincide. -/
theorem eq_of_isPath (hP : G.IsGeneralizedPolygon m) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length + q.length < 2 * m) : p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hclen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have h1 : G.egirth ≤ c.length := hc.egirth_le_length
  have h2 : (c.length : ℕ∞) ≤ p.length + q.length := by exact_mod_cast hclen
  have h3 : ((p.length + q.length : ℕ) : ℕ∞) < (2 * m : ℕ) := by exact_mod_cast hlen
  rw [hP.egirth_eq] at h1
  exact not_lt_of_ge (h1.trans h2) h3

/-- If `0 < G.dist u y` in a generalized `m`-gon, then `u` has a neighbour at distance
`G.dist u y - 1` from `y`. -/
theorem exists_adj_dist_eq_sub_one (hP : G.IsGeneralizedPolygon m) {u y : V}
    (hpos : 0 < G.dist u y) : ∃ z, G.Adj u z ∧ G.dist z y = G.dist u y - 1 := by
  obtain ⟨p, _, hplen⟩ := hP.connected.exists_path_of_dist u y
  have hp_pos : 0 < p.length := hplen ▸ hpos
  cases hp : p with
  | nil => simp [hp] at hp_pos
  | @cons _ z _ huz p' =>
    have hsub : p'.IsSubwalk (Walk.cons huz p') := Walk.isSubwalk_cons p' huz
    have hplen' : (Walk.cons huz p').length = G.dist u y := hp ▸ hplen
    have htail := length_eq_dist_of_subwalk hplen' hsub
    simp only [Walk.length_cons] at hplen'
    exact ⟨z, huz, by omega⟩

/-- If `0 < G.dist x u < m` in a generalized `m`-gon, then `u` has a unique neighbour at distance
`G.dist x u - 1` from `x`. -/
theorem existsUnique_adj_dist_sub_one (hP : G.IsGeneralizedPolygon m) {x u : V}
    (hpos : 0 < G.dist x u) (hlt : G.dist x u < m) :
    ∃! v, G.Adj u v ∧ G.dist x v = G.dist x u - 1 := by
  classical
  obtain ⟨v₀, hv₀_adj, hv₀_dist⟩ :=
    hP.exists_adj_dist_eq_sub_one (u := u) (y := x) (by rwa [dist_comm])
  rw [dist_comm (u := v₀) (v := x), dist_comm (u := u) (v := x)] at hv₀_dist
  refine ⟨v₀, ⟨hv₀_adj, hv₀_dist⟩, ?_⟩
  rintro v ⟨huv, hvdist⟩
  obtain ⟨q, hq, hqlen⟩ := hP.connected.exists_path_of_dist x v
  obtain ⟨q₀, hq₀, hq₀len⟩ := hP.connected.exists_path_of_dist x v₀
  have hu_not_q : u ∉ q.support := by
    intro hu
    have hle := Walk.length_takeUntil_le_length q hu
    have hdist : G.dist x u ≤ (q.takeUntil u hu).length := SimpleGraph.dist_le _
    omega
  have hu_not_q₀ : u ∉ q₀.support := by
    intro hu
    have hle := Walk.length_takeUntil_le_length q₀ hu
    have hdist : G.dist x u ≤ (q₀.takeUntil u hu).length := SimpleGraph.dist_le _
    omega
  have heq : q.concat huv.symm = q₀.concat hv₀_adj.symm :=
    hP.eq_of_isPath (hq.concat hu_not_q huv.symm) (hq₀.concat hu_not_q₀ hv₀_adj.symm)
      (by simp [hqlen, hq₀len]; omega)
  exact (Walk.concat_inj heq).1

/-- In a generalized `m`-gon where every vertex has degree at least `2`, every vertex has a vertex
at every distance `k ≤ m`. -/
theorem exists_dist_eq_of_two_le_degree [∀ v, Fintype (G.neighborSet v)]
    (hP : G.IsGeneralizedPolygon m) (hdeg : ∀ v, 2 ≤ G.degree v) (x : V) :
    ∀ k ≤ m, ∃ u : V, G.dist x u = k := by
  classical
  intro k hk
  induction k with
  | zero => exact ⟨x, dist_self⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hk)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj x).mp (by have := hdeg x; omega)
      have hx : w = x := (hP.connected.dist_eq_zero_iff).mp (by rwa [dist_comm])
      exact ⟨u, by simpa [hx] using hu⟩
    · obtain ⟨v₀, ⟨hwv₀, _⟩, huniq⟩ :=
        hP.existsUnique_adj_dist_sub_one (x := x) (u := w) (by omega) (by omega)
      have hcard : 0 < ((G.neighborFinset w).erase v₀).card := by
        rw [card_erase_of_mem ((G.mem_neighborFinset w v₀).mpr hwv₀), card_neighborFinset_eq_degree]
        have := hdeg w
        omega
      obtain ⟨u, hu⟩ := card_pos.mp hcard
      rw [mem_erase, mem_neighborFinset] at hu
      have hne : G.dist x u ≠ k - 1 := fun h ↦ hu.1 (huniq u ⟨hu.2, by simpa [hw] using h⟩)
      have hdiff := Adj.diff_dist_adj (u := x) hu.2
      have hne' := hP.dist_ne_of_adj x hu.2
      rw [hw] at hdiff hne'
      exact ⟨u, by omega⟩

/-- Every neighbour of a vertex at distance `m` from `x` in a generalized `m`-gon is at distance
`m - 1` from `x`. -/
theorem dist_eq_sub_one_of_dist_eq_of_adj (hP : G.IsGeneralizedPolygon m) {x u y : V}
    (hxu : G.dist x u = m) (huy : G.Adj u y) : G.dist x y = m - 1 := by
  have hdiff := Adj.diff_dist_adj (u := x) huy
  have hle : G.dist x y ≤ m := hP.dist_le x y
  have hne : G.dist x y ≠ G.dist x u := hP.dist_ne_of_adj x huy
  omega

/-- If `x` and `u` are opposite (`G.dist x u = m`) and `z` is a neighbour of `x`, then `u` has a
unique neighbour `y` at distance `m - 2` from `z`. -/
theorem existsUnique_adj_dist_sub_two_of_dist_eq (hP : G.IsGeneralizedPolygon m) {x u z : V}
    (hxu : G.dist x u = m) (hxz : G.Adj x z) :
    ∃! y, G.Adj u y ∧ G.dist z y = m - 2 := by
  classical
  have htwo := hP.two_le
  have huz : G.dist u z = m - 1 :=
    hP.dist_eq_sub_one_of_dist_eq_of_adj (x := u) (u := x) (y := z) (by rwa [dist_comm]) hxz
  obtain ⟨y₀, huy₀, hy₀z⟩ := hP.exists_adj_dist_eq_sub_one (u := u) (y := z) (by rw [huz]; omega)
  rw [dist_comm (u := y₀) (v := z), huz] at hy₀z
  refine ⟨y₀, ⟨huy₀, hy₀z⟩, ?_⟩
  rintro y ⟨huy, hydist⟩
  obtain ⟨p, hp, hplen⟩ := hP.connected.exists_path_of_dist z y
  obtain ⟨p₀, hp₀, hplen₀⟩ := hP.connected.exists_path_of_dist z y₀
  have hu_not_p : u ∉ p.support := by
    intro hu
    have hle := Walk.length_takeUntil_le_length p hu
    have hdist : G.dist z u ≤ (p.takeUntil u hu).length := SimpleGraph.dist_le _
    rw [dist_comm (u := z) (v := u)] at hdist
    omega
  have hu_not_p₀ : u ∉ p₀.support := by
    intro hu
    have hle := Walk.length_takeUntil_le_length p₀ hu
    have hdist : G.dist z u ≤ (p₀.takeUntil u hu).length := SimpleGraph.dist_le _
    rw [dist_comm (u := z) (v := u)] at hdist
    omega
  have heq : p.concat huy.symm = p₀.concat huy₀.symm :=
    hP.eq_of_isPath (hp.concat hu_not_p huy.symm) (hp₀.concat hu_not_p₀ huy₀.symm)
      (by simp [hplen, hplen₀]; omega)
  exact (Walk.concat_inj heq).1

/-- Opposite vertices in a locally finite generalized `m`-gon have the same degree. -/
theorem degree_eq_of_dist_eq [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon m)
    {x u : V} (hxu : G.dist x u = m) : G.degree x = G.degree u := by
  classical
  have fwd (z : G.neighborSet x) :=
    hP.existsUnique_adj_dist_sub_two_of_dist_eq hxu ((G.mem_neighborSet x z.val).mp z.property)
  have bwd (y : G.neighborSet u) :=
    hP.existsUnique_adj_dist_sub_two_of_dist_eq (by rwa [dist_comm])
      ((G.mem_neighborSet u y.val).mp y.property)
  let e : G.neighborSet x ≃ G.neighborSet u :=
    { toFun := fun z ↦
        ⟨Classical.choose (fwd z).exists,
          (G.mem_neighborSet u _).mpr (Classical.choose_spec (fwd z).exists).1⟩
      invFun := fun y ↦
        ⟨Classical.choose (bwd y).exists,
          (G.mem_neighborSet x _).mpr (Classical.choose_spec (bwd y).exists).1⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        let y : G.neighborSet u :=
          ⟨Classical.choose (fwd z).exists,
            (G.mem_neighborSet u _).mpr (Classical.choose_spec (fwd z).exists).1⟩
        have hy := Classical.choose_spec (fwd z).exists
        have hz' := Classical.choose_spec (bwd y).exists
        exact (bwd y).unique hz' ⟨(G.mem_neighborSet x z.val).mp z.property,
          by rw [dist_comm]; exact hy.2⟩
      right_inv := fun y ↦ by
        apply Subtype.ext
        let z : G.neighborSet x :=
          ⟨Classical.choose (bwd y).exists,
            (G.mem_neighborSet x _).mpr (Classical.choose_spec (bwd y).exists).1⟩
        have hz := Classical.choose_spec (bwd y).exists
        have hy' := Classical.choose_spec (fwd z).exists
        exact (fwd z).unique hy' ⟨(G.mem_neighborSet u y.val).mp y.property,
          by rw [dist_comm]; exact hz.2⟩ }
  rw [← G.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

private theorem dist_eq_of_opp_adj_not_adj (hP : G.IsGeneralizedPolygon m) {x z u y : V}
    (hzu : G.dist z u = m) (hxz : G.Adj x z) (huy : G.Adj u y)
    (hnot : G.dist x y ≠ m - 2) : G.dist x y = m := by
  have hux : G.dist x u = m - 1 := by
    rw [dist_comm]
    exact hP.dist_eq_sub_one_of_dist_eq_of_adj (x := u) (u := z) (by rwa [dist_comm]) hxz.symm
  have hdiff := Adj.diff_dist_adj (u := x) huy
  have hne := hP.dist_ne_of_adj x huy
  have hle := hP.dist_le x y
  rw [hux] at hdiff hne
  omega

/-- In a thick generalized `m`-gon, vertices at distance `2` have the same degree. -/
theorem degree_eq_of_dist_eq_two [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon m)
    (hT : G.IsThick) {x x' : V} (hdist : G.dist x x' = 2) : G.degree x = G.degree x' := by
  classical
  have h2 : G.edist x x' = 2 := by
    rw [← (hP.connected x x').coe_dist_eq_edist, hdist]
    rfl
  obtain ⟨-, -, ⟨z, hz⟩⟩ := edist_eq_two_iff.mp h2
  rw [mem_commonNeighbors] at hz
  obtain ⟨u, hzu⟩ :=
    hP.exists_dist_eq_of_two_le_degree (fun v ↦ le_trans (by decide) (hT v)) z m le_rfl
  obtain ⟨y₁, _, hy₁_uniq⟩ := hP.existsUnique_adj_dist_sub_two_of_dist_eq hzu hz.1.symm
  obtain ⟨y₂, _, hy₂_uniq⟩ := hP.existsUnique_adj_dist_sub_two_of_dist_eq hzu hz.2.symm
  have hcard : 0 < (((G.neighborFinset u).erase y₁).erase y₂).card := by
    have h1 := pred_card_le_card_erase (s := G.neighborFinset u) (a := y₁)
    have h2' := pred_card_le_card_erase (s := (G.neighborFinset u).erase y₁) (a := y₂)
    have hdeg := hT u
    rw [card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hcard
  simp only [mem_erase, mem_neighborFinset] at hy
  rcases hy with ⟨hy2, hy1, huy⟩
  have hx_dist : G.dist x y = m :=
    hP.dist_eq_of_opp_adj_not_adj hzu hz.1 huy (fun h ↦ hy1 (hy₁_uniq y ⟨huy, h⟩))
  have hx'_dist : G.dist x' y = m :=
    hP.dist_eq_of_opp_adj_not_adj hzu hz.2 huy (fun h ↦ hy2 (hy₂_uniq y ⟨huy, h⟩))
  exact (hP.degree_eq_of_dist_eq hx_dist).trans (hP.degree_eq_of_dist_eq hx'_dist).symm

/-- In a thick generalized `m`-gon, any two vertices of the same colour have the same degree. -/
theorem degree_eq_of_color_eq [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon m)
    (hT : G.IsThick) (c : G.Coloring Bool) {x y : V} (hxy : c x = c y) :
    G.degree x = G.degree y := by
  obtain ⟨p⟩ := hP.connected x y
  suffices ∀ {n : ℕ} {x y : V} (p : G.Walk x y), p.length = n → c x = c y → G.degree x = G.degree y
      from this p rfl hxy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y p hp hcol
    match p with
    | .nil => rfl
    | .cons hxa .nil => exact absurd hcol (c.valid hxa)
    | .cons hxa (.cons (v := x') hax' q) =>
      have hdeg_step : G.degree x = G.degree x' := by
        rcases eq_or_ne x x' with rfl | hne
        · rfl
        · exact hP.degree_eq_of_dist_eq_two hT (hP.dist_eq_two_of_adj_adj hxa hax' hne)
      have hc' : c x' = c y := by
        have h1 := c.valid hxa
        have h2 := c.valid hax'
        cases cx : c x <;> cases ca : c _ <;> cases cx' : c x' <;> cases cy : c y <;> simp_all
      have hlen : q.length < n := by simp at hp; omega
      exact hdeg_step.trans (ih q.length hlen q rfl hc')

/-- **Orders** (Brouwer–Haemers, Proposition 9.6.1 (ii)). A thick generalized `m`-gon has an
order `(s, t)` for each `Bool`-colouring, with `s = t` when `m` is odd. -/
theorem exists_hasOrder [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon m)
    (hT : G.IsThick) (c : G.Coloring Bool) :
    ∃ s t, G.HasOrder c s t ∧ (Odd m → s = t) := by
  obtain ⟨p₀, hp₀⟩ := hP.exists_color_eq c false
  obtain ⟨l₀, hl₀⟩ := hP.exists_color_eq c true
  refine ⟨G.degree l₀ - 1, G.degree p₀ - 1, ?_, ?_⟩
  · intro v
    cases hv : c v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdeg := hP.degree_eq_of_color_eq hT c (hv.trans hp₀.symm)
      have h3 := hT p₀
      omega
    · simp only [↓reduceIte]
      have hdeg := hP.degree_eq_of_color_eq hT c (hv.trans hl₀.symm)
      have h3 := hT l₀
      omega
  · intro hodd
    obtain ⟨u, hpu⟩ :=
      hP.exists_dist_eq_of_two_le_degree (fun v ↦ le_trans (by decide) (hT v)) p₀ m le_rfl
    have hdeg_pu : G.degree p₀ = G.degree u := hP.degree_eq_of_dist_eq hpu
    have hcu : c p₀ ≠ c u := by
      rw [← hP.odd_dist_iff c, hpu]
      exact hodd
    have hu_true : c u = true := by cases hu : c u <;> simp_all
    have hdeg_ul : G.degree u = G.degree l₀ :=
      hP.degree_eq_of_color_eq hT c (hu_true.trans hl₀.symm)
    omega

/-- In a locally finite generalized `m`-gon of order `(s, t)`, both `s` and `t` are at least
`1`. -/
theorem one_le_of_hasOrder [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon m)
    {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) : 1 ≤ s ∧ 1 ≤ t := by
  classical
  have hne_top : G.egirth ≠ ⊤ := hP.egirth_eq ▸ ENat.natCast_ne_top _
  obtain ⟨a, w, hw, -⟩ := exists_egirth_eq_length.mpr (egirth_eq_top.not.mp hne_top)
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  cases w with
  | nil => simp at hlen3
  | @cons _ b _ hab p =>
    have hcyc := (Walk.cons_isCycle_iff p hab).mp hw
    have hplen : 2 ≤ p.length := by simp at hlen3; omega
    have ha_deg : 2 ≤ G.degree a := by
      cases hr : p.reverse with
      | nil =>
        have hlen0 : p.length = 0 := by simpa [Walk.length_reverse] using congrArg Walk.length hr
        omega
      | @cons _ u _ hau _ =>
        have hmem : s(a, u) ∈ p.edges := by rw [← List.mem_reverse, ← Walk.edges_reverse, hr]; simp
        have hub : u ≠ b := fun h ↦ hcyc.2 (h ▸ hmem)
        rw [← card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨b, (G.mem_neighborFinset a b).mpr hab, u, (G.mem_neighborFinset a u).mpr hau, hub.symm⟩
    have hb_deg : 2 ≤ G.degree b := by
      cases hp : p with
      | nil => simp [hp] at hplen
      | @cons _ d _ hbd r =>
        have hrlen : 1 ≤ r.length := by simp [hp] at hplen; omega
        cases hr : r with
        | nil => simp [hr] at hrlen
        | @cons _ _ _ hde r' =>
          have hnodup : p.support.Nodup := hcyc.1.support_nodup
          rw [hp, hr] at hnodup
          have had : a ≠ d := fun h ↦
            (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ Walk.end_mem_support r')
          rw [← card_neighborFinset_eq_degree]
          exact Finset.one_lt_card.mpr
            ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, d, (G.mem_neighborFinset b d).mpr hbd, had⟩
    have hc_ne : c a ≠ c b := c.valid hab
    cases hca : c a <;> cases hcb : c b <;> simp_all [HasOrder]

/-! ### Generalized quadrangles (`m = 4`) -/

section Quadrangle

/-- In a generalized `m`-gon with `3 ≤ m`, two vertices at distance `2` have a unique common
neighbour. -/
theorem existsUnique_commonNeighbor_of_dist_eq_two (hP : G.IsGeneralizedPolygon m) (hm : 3 ≤ m)
    {x y : V} (hdist : G.dist x y = 2) : ∃! l, G.Adj x l ∧ G.Adj l y := by
  have hne : x ≠ y := by rintro rfl; simp at hdist
  have h2 : G.edist x y = 2 := by
    rw [← (hP.connected x y).coe_dist_eq_edist, hdist]
    rfl
  obtain ⟨-, -, ⟨l₀, hl₀⟩⟩ := edist_eq_two_iff.mp h2
  rw [mem_commonNeighbors] at hl₀
  refine ⟨l₀, ⟨hl₀.1, hl₀.2.symm⟩, ?_⟩
  rintro l ⟨hxl, hly⟩
  have h1 : (Walk.cons hxl (Walk.cons hly Walk.nil)).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hxl.ne, hne⟩, hly.ne⟩
  have h2' : (Walk.cons hl₀.1 (Walk.cons hl₀.2.symm Walk.nil)).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hl₀.1.ne, hne⟩, hl₀.2.symm.ne⟩
  have heq := hP.eq_of_isPath h1 h2' (by simp; omega)
  exact congrArg Walk.snd heq

private lemma path_len4_ne_len2_of_gq (hP : G.IsGeneralizedPolygon 4) {x y z l l₁ l₂ : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hl12 : l₁ ≠ l₂)
    (c : G.Coloring Bool) (hcx : c x = false) (hcy : c y = false)
    (hcl1 : c l₁ = true) (hcl2 : c l₂ = true)
    (hxl : G.Adj x l) (hly : G.Adj l y)
    (hxl1 : G.Adj x l₁) (hl1z : G.Adj l₁ z) (hzl2 : G.Adj z l₂) (hl2y : G.Adj l₂ y) : False := by
  have hp1 : (Walk.cons hxl (Walk.cons hly Walk.nil)).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hxl.ne, hxy⟩, hly.ne⟩
  have hp2 :
      (Walk.cons hxl1 (Walk.cons hl1z (Walk.cons hzl2 (Walk.cons hl2y Walk.nil)))).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    have hx_l2 : x ≠ l₂ := fun h ↦ by simp [h, hcl2] at hcx
    have hl1_y : l₁ ≠ y := fun h ↦ by simp [h, hcy] at hcl1
    exact ⟨⟨hxl1.ne, hxz, hx_l2, hxy⟩, ⟨hl1z.ne, hl12, hl1_y⟩, ⟨hzl2.ne, hyz.symm⟩, hl2y.ne⟩
  have heq := hP.eq_of_isPath hp1 hp2 (by simp)
  have hlen := congrArg Walk.length heq
  simp at hlen

private lemma path_len3_eq_of_gq (hP : G.IsGeneralizedPolygon 4) {l₀ y q₁ q₂ l₁ l₂ : V}
    (c : G.Coloring Bool) (hcl₀ : c l₀ = true) (hcy : c y = false)
    (hl1₀ : l₀ ≠ l₁) (hl2₀ : l₀ ≠ l₂) (hq1y : q₁ ≠ y) (hq2y : q₂ ≠ y)
    (h₀₁ : G.Adj l₀ q₁) (h₁₁ : G.Adj q₁ l₁) (h₁y : G.Adj l₁ y)
    (h₀₂ : G.Adj l₀ q₂) (h₂₂ : G.Adj q₂ l₂) (h₂y : G.Adj l₂ y) : q₁ = q₂ := by
  have hl0_y : l₀ ≠ y := fun h ↦ by simp [h, hcy] at hcl₀
  have hp1 : (Walk.cons h₀₁ (Walk.cons h₁₁ (Walk.cons h₁y Walk.nil))).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨h₀₁.ne, hl1₀, hl0_y⟩, ⟨h₁₁.ne, hq1y⟩, h₁y.ne⟩
  have hp2 : (Walk.cons h₀₂ (Walk.cons h₂₂ (Walk.cons h₂y Walk.nil))).IsPath := by
    simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨h₀₂.ne, hl2₀, hl0_y⟩, ⟨h₂₂.ne, hq2y⟩, h₂y.ne⟩
  have heq := hP.eq_of_isPath hp1 hp2 (by simp)
  exact congrArg Walk.snd heq

private theorem gq_unique_point_on_line_dist_two (hP : G.IsGeneralizedPolygon 4)
    (c : G.Coloring Bool) {l₀ p : V} (hcl₀ : c l₀ = true) (hcp : c p = false)
    (hdist : G.dist l₀ p = 3) : ∃! q, G.Adj l₀ q ∧ G.dist q p = 2 := by
  obtain ⟨q₀, hq₀_adj, hq₀p⟩ := hP.exists_adj_dist_eq_sub_one (u := l₀) (y := p) (by omega)
  rw [hdist] at hq₀p
  refine ⟨q₀, ⟨hq₀_adj, hq₀p⟩, ?_⟩
  rintro q ⟨hl₀q, hqp⟩
  have hqp_ne : q ≠ p := by rintro rfl; simp at hqp
  have hq₀p_ne : q₀ ≠ p := by rintro rfl; simp at hq₀p
  obtain ⟨l₁, ⟨hql1, hl1p⟩, _⟩ := hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hqp
  obtain ⟨l₂, ⟨hq₀l2, hl2p⟩, _⟩ := hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hq₀p
  have hl1₀ : l₀ ≠ l₁ := by
    rintro rfl
    have : G.dist l₀ p ≤ 1 := SimpleGraph.dist_le hl1p.toWalk
    omega
  have hl2₀ : l₀ ≠ l₂ := by
    rintro rfl
    have : G.dist l₀ p ≤ 1 := SimpleGraph.dist_le hl2p.toWalk
    omega
  exact path_len3_eq_of_gq hP c hcl₀ hcp hl1₀ hl2₀ hqp_ne hq₀p_ne
    hl₀q hql1 hl1p hq₀_adj hq₀l2 hl2p

private theorem pointGraph_degree_of_gq [Fintype V] [DecidableEq V] [∀ v, Fintype (G.neighborSet v)]
    (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t)
    (x : {v // c v = false}) : (G.pointGraph c false).degree x = s * (t + 1) := by
  classical
  let T := (G.neighborFinset x.val).sigma fun l ↦ (G.neighborFinset l).erase x.val
  have hcardT : T.card = s * (t + 1) := by
    rw [card_sigma]
    have hsum : ∑ l ∈ G.neighborFinset x.val, ((G.neighborFinset l).erase x.val).card =
        ∑ _l ∈ G.neighborFinset x.val, s := by
      refine sum_congr rfl fun l hl ↦ ?_
      rw [mem_neighborFinset] at hl
      have hcl : c l = true := by
        have := c.valid hl
        cases hl' : c l <;> simp_all [x.property]
      rw [card_erase_of_mem ((G.mem_neighborFinset l x.val).mpr hl.symm),
        card_neighborFinset_eq_degree, hc.degree_eq_of_true hcl]
      omega
    rw [hsum, sum_const, card_neighborFinset_eq_degree, hc.degree_eq_of_false x.property,
      smul_eq_mul, mul_comm]
  rw [← hcardT, ← card_neighborFinset_eq_degree]
  refine card_bij (fun y hy ↦ ?_) ?_ ?_ ?_
  · have hadj : G.dist x.val y.val = 2 :=
      (pointGraph_adj c false).mp (((G.pointGraph c false).mem_neighborFinset x y).mp hy)
    exact ⟨Classical.choose (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hadj).exists,
      y.val⟩
  · intro y hy
    have hadj : G.dist x.val y.val = 2 :=
      (pointGraph_adj c false).mp (((G.pointGraph c false).mem_neighborFinset x y).mp hy)
    have hspec := Classical.choose_spec
      (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hadj).exists
    have hne : y.val ≠ x.val := by rintro heq; rw [heq, dist_self] at hadj; omega
    simp [T, hspec.1, hspec.2, hne]
  · intro y₁ _ y₂ _ heq
    exact Subtype.ext (by simpa using congrArg Sigma.snd heq)
  · rintro ⟨l, y⟩ hly
    simp only [T, mem_sigma, mem_neighborFinset, mem_erase] at hly
    rcases hly with ⟨hxl, hyx, hly⟩
    have hcy : c y = false := by
      have h1 := c.valid hxl
      have h2 := c.valid hly
      cases cy' : c y <;> cases cl' : c l <;> simp_all [x.property]
    have hdist : G.dist x.val y = 2 := hP.dist_eq_two_of_adj_adj hxl hly hyx.symm
    refine ⟨⟨y, hcy⟩, ((G.pointGraph c false).mem_neighborFinset x _).mpr
      ((pointGraph_adj c false).mpr hdist), ?_⟩
    apply Sigma.ext
    · exact ((hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hdist).unique
        (Classical.choose_spec
          (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hdist).exists)
        ⟨hxl, hly⟩)
    · simp

private theorem pointGraph_commonNeighbors_of_adj [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool}
    {s t : ℕ} (hc : G.HasOrder c s t) {x y : {v // c v = false}}
    (hxy : (G.pointGraph c false).Adj x y) :
    Fintype.card ((G.pointGraph c false).commonNeighbors x y) = s - 1 := by
  classical
  have hadj : G.dist x.val y.val = 2 := (pointGraph_adj c false).mp hxy
  have hxy_ne : x.val ≠ y.val := by rintro h; rw [h, dist_self] at hadj; omega
  obtain ⟨l, ⟨hxl, hly⟩, huniq⟩ := hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hadj
  have hcl : c l = true := by
    have := c.valid hxl
    cases hl' : c l <;> simp_all [x.property]
  have hcard : (((G.neighborFinset l).erase x.val).erase y.val).card = s - 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy_ne.symm, (G.mem_neighborFinset l y.val).mpr hly⟩),
      card_erase_of_mem ((G.mem_neighborFinset l x.val).mpr hxl.symm),
      card_neighborFinset_eq_degree, hc.degree_eq_of_true hcl]
    omega
  rw [← hcard, ← Set.toFinset_card]
  refine card_bij (fun z _ ↦ z.val) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj] at hz
    rcases hz with ⟨hxz, hyz⟩
    have hxz_ne : x.val ≠ z.val := by rintro h; rw [h, dist_self] at hxz; omega
    have hyz_ne : y.val ≠ z.val := by rintro h; rw [h, dist_self] at hyz; omega
    obtain ⟨l₁, ⟨hxl1, hl1z⟩, _⟩ := hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hxz
    obtain ⟨l₂, ⟨hyl2, hl2z⟩, _⟩ := hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hyz
    have hlz : G.Adj l z.val := by
      by_contra hnlz
      have hcl1 : c l₁ = true := by
        have := c.valid hxl1
        cases hl' : c l₁ <;> simp_all [x.property]
      have hcl2 : c l₂ = true := by
        have := c.valid hyl2
        cases hl' : c l₂ <;> simp_all [y.property]
      have hl1_ne : l ≠ l₁ := fun h ↦ hnlz (h ▸ hl1z)
      have hl12_ne : l₁ ≠ l₂ := fun h ↦ hl1_ne (huniq l₁ ⟨hxl1, h ▸ hyl2.symm⟩).symm
      exact path_len4_ne_len2_of_gq hP hxy_ne hxz_ne hyz_ne hl12_ne c
        x.property y.property hcl1 hcl2 hxl hly hxl1 hl1z hl2z.symm hyl2.symm
    exact mem_erase.mpr ⟨hyz_ne.symm, mem_erase.mpr ⟨hxz_ne.symm,
      (G.mem_neighborFinset l z.val).mpr hlz⟩⟩
  · intro z hz
    simp only [mem_erase, mem_neighborFinset] at hz
    rcases hz with ⟨hzy, hzx, hlz⟩
    have hcz : c z = false := by
      have := c.valid hlz
      cases hz' : c z <;> simp_all
    refine ⟨⟨z, hcz⟩, ?_, rfl⟩
    simp [mem_commonNeighbors, hP.dist_eq_two_of_adj_adj hxl hlz hzx.symm,
      hP.dist_eq_two_of_adj_adj hly.symm hlz hzy.symm]

private theorem gq_dist_eq_four_of_not_adj (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool}
    {x y : {v // c v = false}} (hne : x ≠ y) (hnadj : ¬(G.pointGraph c false).Adj x y) :
    G.dist x.val y.val = 4 := by
  have hxy_ne : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
  have hle : G.dist x.val y.val ≤ 4 := hP.dist_le x.val y.val
  have hev : Even (G.dist x.val y.val) :=
    (hP.even_dist_iff c).mpr (x.property.trans y.property.symm)
  have hpos : 0 < G.dist x.val y.val := hP.connected.pos_dist_of_ne hxy_ne
  have hne2 : G.dist x.val y.val ≠ 2 := fun h ↦ hnadj ((pointGraph_adj c false).mpr h)
  obtain ⟨k, hk⟩ := hev
  omega

private theorem pointGraph_commonNeighbors_of_not_adj [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.neighborSet v)] (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool}
    {s t : ℕ} (hc : G.HasOrder c s t) {x y : {v // c v = false}} (hne : x ≠ y)
    (hnadj : ¬(G.pointGraph c false).Adj x y) :
    Fintype.card ((G.pointGraph c false).commonNeighbors x y) = t + 1 := by
  classical
  have hdist_xy : G.dist x.val y.val = 4 := hP.gq_dist_eq_four_of_not_adj hne hnadj
  rw [← hc.degree_eq_of_false x.property, ← card_neighborFinset_eq_degree, ← Set.toFinset_card]
  refine card_bij (fun z hz ↦ ?_) ?_ ?_ ?_
  · have hxz : G.dist x.val z.val = 2 := by
      simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj] at hz
      exact hz.1
    exact Classical.choose (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hxz).exists
  · intro z hz
    simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj] at hz
    have hspec := Classical.choose_spec
      (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hz.1).exists
    exact (G.mem_neighborFinset x.val _).mpr hspec.1
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj] at hz₁ hz₂
    have hspec1 := Classical.choose_spec
      (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hz₁.1).exists
    have hspec2 := Classical.choose_spec
      (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hz₂.1).exists
    set l := Classical.choose
      (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hz₁.1).exists
    have hcl : c l = true := by
      have := c.valid hspec1.1
      cases hl' : c l <;> simp_all [x.property]
    have hly : G.dist l y.val = 3 := by
      rw [dist_comm]
      exact hP.dist_eq_sub_one_of_dist_eq_of_adj (x := y.val) (u := x.val) (by rwa [dist_comm])
        hspec1.1
    have huniq := hP.gq_unique_point_on_line_dist_two c hcl y.property hly
    exact Subtype.ext (huniq.unique ⟨hspec1.2, by rw [dist_comm]; exact hz₁.2⟩
      ⟨heq ▸ hspec2.2, by rw [dist_comm]; exact hz₂.2⟩)
  · intro l hl
    rw [mem_neighborFinset] at hl
    have hly : G.dist l y.val = 3 := by
      rw [dist_comm]
      exact hP.dist_eq_sub_one_of_dist_eq_of_adj (x := y.val) (u := x.val) (by rwa [dist_comm]) hl
    obtain ⟨z, hlz, hzy⟩ := hP.exists_adj_dist_eq_sub_one (u := l) (y := y.val) (by omega)
    rw [hly] at hzy
    have hcz : c z = false := by
      have h1 := c.valid hl; have h2 := c.valid hlz
      cases cz' : c z <;> cases cl' : c l <;> simp_all [x.property]
    have hxz_dist : G.dist x.val z = 2 :=
      hP.dist_eq_two_of_adj_adj hl hlz (by rintro rfl; omega)
    refine ⟨⟨z, hcz⟩, ?_, ?_⟩
    · simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj]
      exact ⟨hxz_dist, by rw [dist_comm]; exact hzy⟩
    · exact ((hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hxz_dist).unique
        (Classical.choose_spec
          (hP.existsUnique_commonNeighbor_of_dist_eq_two (by decide) hxz_dist).exists)
        ⟨hl, hlz⟩)

private theorem gq_line_point_dist_one_or_three (hP : G.IsGeneralizedPolygon 4)
    (c : G.Coloring Bool) {l₀ p : V} (hl₀ : c l₀ = true) (hp : c p = false) :
    G.Adj l₀ p ∨ G.dist l₀ p = 3 := by
  have hle : G.dist l₀ p ≤ 4 := hP.dist_le l₀ p
  have hodd : Odd (G.dist l₀ p) := (hP.odd_dist_iff c).mpr (by simp [hl₀, hp])
  obtain ⟨k, hk⟩ := hodd
  have h1_or_3 : G.dist l₀ p = 1 ∨ G.dist l₀ p = 3 := by omega
  exact h1_or_3.imp dist_eq_one_iff_adj.mp id

private theorem gq_card_points_adj_line [∀ v, Fintype (G.neighborSet v)]
    {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t)
    {l₀ : V} (hl₀ : c l₀ = true) {S₁ : Finset {v // c v = false}}
    (hS₁ : ∀ p, p ∈ S₁ ↔ G.Adj l₀ p.val) : S₁.card = s + 1 := by
  classical
  rw [← hc.degree_eq_of_true hl₀, ← card_neighborFinset_eq_degree]
  refine card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · exact (G.mem_neighborFinset l₀ p.val).mpr ((hS₁ p).mp hp)
  · intro p hp
    rw [mem_neighborFinset] at hp
    have hcp : c p = false := by
      have := c.valid hp
      cases hp' : c p <;> simp_all
    exact ⟨⟨p, hcp⟩, (hS₁ ⟨p, hcp⟩).mpr hp, rfl⟩

private theorem gq_card_points_of_dist_three [Fintype V] [∀ v, Fintype (G.neighborSet v)]
    (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t)
    {l₀ : V} (hl₀ : c l₀ = true) :
    (univ.filter fun p : {v // c v = false} ↦ G.dist l₀ p.val = 3).card = (s + 1) * (s * t) := by
  classical
  let S₁ : Finset {v // c v = false} := univ.filter fun p ↦ G.Adj l₀ p.val
  let S₃ : Finset {v // c v = false} := univ.filter fun p ↦ G.dist l₀ p.val = 3
  have hS₁ : ∀ p, p ∈ S₁ ↔ G.Adj l₀ p.val := fun p ↦ by simp [S₁]
  have hdisj : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun p hp1 hp3 ↦ by
    simp only [S₁, S₃, mem_filter, mem_univ, true_and] at hp1 hp3
    have h1 : G.dist l₀ p.val = 1 := dist_eq_one_iff_adj.mpr hp1
    omega
  have hunion : univ = S₁ ∪ S₃ := by
    ext p
    simpa [S₁, S₃] using hP.gq_line_point_dist_one_or_three c hl₀ p.property
  have hcard1 : S₁.card = s + 1 := gq_card_points_adj_line hc hl₀ hS₁
  have huniq_q : ∀ p ∈ S₃, ∃! q, q ∈ S₁ ∧ (G.pointGraph c false).Adj q p := by
    intro p hp
    simp only [S₃, mem_filter, mem_univ, true_and] at hp
    obtain ⟨q₀, ⟨hq₀_adj, hq₀p⟩, hq₀_uniq⟩ :=
      hP.gq_unique_point_on_line_dist_two c hl₀ p.property hp
    have hcq₀ : c q₀ = false := by have := c.valid hq₀_adj; cases hq' : c q₀ <;> simp_all
    refine ⟨⟨q₀, hcq₀⟩, ⟨(hS₁ _).mpr hq₀_adj, (pointGraph_adj c false).mpr hq₀p⟩, ?_⟩
    rintro q ⟨hqS₁, hqp⟩
    exact Subtype.ext (hq₀_uniq q.val ⟨(hS₁ q).mp hqS₁, (pointGraph_adj c false).mp hqp⟩)
  let T₃ := S₁.sigma fun q ↦ (G.pointGraph c false).neighborFinset q \ S₁
  have hcard_S₃ : S₃.card = T₃.card := by
    refine card_bij (fun p hp ↦ ⟨Classical.choose (huniq_q p hp).exists, p⟩) ?_ ?_ ?_
    · intro p hp
      have hspec := Classical.choose_spec (huniq_q p hp).exists
      simp only [T₃, mem_sigma, mem_sdiff, mem_neighborFinset]
      exact ⟨hspec.1, hspec.2, disjoint_right.mp hdisj hp⟩
    · intro _ _ _ _ heq; simpa using congrArg Sigma.snd heq
    · rintro ⟨q, p⟩ hqp
      simp only [T₃, mem_sigma, mem_sdiff, mem_neighborFinset] at hqp
      have hpS₃ : p ∈ S₃ := (mem_union.mp (hunion ▸ mem_univ p)).resolve_left hqp.2.2
      refine ⟨p, hpS₃, Sigma.ext ((huniq_q p hpS₃).unique
        (Classical.choose_spec (huniq_q p hpS₃).exists) ⟨hqp.1, hqp.2.1⟩) (by simp)⟩
  rw [hcard_S₃, card_sigma]
  have hsum : ∑ q ∈ S₁, ((G.pointGraph c false).neighborFinset q \ S₁).card =
      ∑ _q ∈ S₁, s * t := by
    refine sum_congr rfl fun q hq ↦ ?_
    have hinter : (G.pointGraph c false).neighborFinset q ∩ S₁ = S₁.erase q := by
      ext q'
      simp only [mem_inter, mem_neighborFinset, mem_erase]
      refine ⟨fun ⟨hadj, hq'⟩ ↦ ⟨fun h ↦ by rw [h, pointGraph_adj, dist_self] at hadj; omega, hq'⟩,
        fun ⟨hne, hq'⟩ ↦ ⟨(pointGraph_adj c false).mpr ?_, hq'⟩⟩
      exact hP.dist_eq_two_of_adj_adj ((hS₁ q).mp hq).symm ((hS₁ q').mp hq')
        (fun h ↦ hne (Subtype.ext h.symm))
    have hcard_diff := card_sdiff_add_card_inter ((G.pointGraph c false).neighborFinset q) S₁
    rw [hinter, card_erase_of_mem hq, hcard1, card_neighborFinset_eq_degree,
      pointGraph_degree_of_gq hP hc q] at hcard_diff
    have hmul : s * (t + 1) = s * t + s := by ring
    omega
  rw [hsum, sum_const, hcard1, smul_eq_mul]

private theorem card_points_of_gq [Fintype V] [∀ v, Fintype (G.neighborSet v)]
    (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) :
    Fintype.card {v // c v = false} = (s + 1) * (s * t + 1) := by
  classical
  obtain ⟨l₀, hl₀⟩ := hP.exists_color_eq c true
  let S₁ : Finset {v // c v = false} := univ.filter fun p ↦ G.Adj l₀ p.val
  let S₃ : Finset {v // c v = false} := univ.filter fun p ↦ G.dist l₀ p.val = 3
  have hdisj : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun p hp1 hp3 ↦ by
    simp only [S₁, S₃, mem_filter, mem_univ, true_and] at hp1 hp3
    have h1 : G.dist l₀ p.val = 1 := dist_eq_one_iff_adj.mpr hp1
    omega
  have hunion : univ = S₁ ∪ S₃ := by
    ext p
    simpa [S₁, S₃] using hP.gq_line_point_dist_one_or_three c hl₀ p.property
  calc Fintype.card {v // c v = false}
      = (univ : Finset {v // c v = false}).card := card_univ.symm
    _ = S₁.card + S₃.card := by rw [hunion, card_union_of_disjoint hdisj]
    _ = (s + 1) + (s + 1) * (s * t) := by
      rw [gq_card_points_adj_line hc hl₀ (fun p ↦ by simp [S₁]),
        hP.gq_card_points_of_dist_three hc hl₀]
    _ = (s + 1) * (s * t + 1) := by ring

/-- **Generalized quadrangles** (Brouwer–Haemers, Theorem 9.6.2). The point graph of a finite
generalized quadrangle (`m = 4`) of order `(s, t)` is strongly regular with parameters
`((s + 1)(st + 1), s(t + 1), s - 1, t + 1)`. -/
theorem isSRGWith_pointGraph [Fintype V] [DecidableEq V] [∀ v, Fintype (G.neighborSet v)]
    (hP : G.IsGeneralizedPolygon 4) {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) :
    (G.pointGraph c false).IsSRGWith ((s + 1) * (s * t + 1)) (s * (t + 1)) (s - 1) (t + 1) where
  card := card_points_of_gq hP hc
  regular := pointGraph_degree_of_gq hP hc
  of_adj _ _ hxy := pointGraph_commonNeighbors_of_adj hP hc hxy
  of_not_adj _ _ hne hnadj := pointGraph_commonNeighbors_of_not_adj hP hc hne hnadj

end Quadrangle

end IsGeneralizedPolygon

/-! ### Complete bipartite graphs as generalized 2-gons -/

section CompleteBipartiteGraph

/-- A complete bipartite graph with at least two vertices on each side is a generalized `2`-gon. -/
theorem completeBipartiteGraph_isGeneralizedPolygon (α β : Type*) [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).IsGeneralizedPolygon 2 where
  two_le := le_rfl
  connected := by
    rw [connected_iff]
    obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
    obtain ⟨b₀⟩ := (inferInstance : Nonempty β)
    refine ⟨fun u v ↦ ?_, ⟨Sum.inl a₀⟩⟩
    cases u with
    | inl a =>
      cases v with
      | inl a' =>
        exact Reachable.trans
          (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (.inl a) (.inr b₀)))
          (Adj.reachable (by simp))
      | inr b => exact Adj.reachable (by simp)
    | inr b =>
      cases v with
      | inl a => exact Adj.reachable (by simp)
      | inr b' =>
        exact Reachable.trans
          (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (.inr b) (.inl a₀)))
          (Adj.reachable (by simp))
  colorable := by simpa using (CompleteBipartiteGraph.bicoloring α β).colorable
  diam_eq := by
    have hadj : ∀ u v : α ⊕ β, (completeBipartiteGraph α β).edist u v ≤ 2 := by
      rintro (a | b) (a' | b')
      · obtain ⟨b₀⟩ := (inferInstance : Nonempty β)
        let w : (completeBipartiteGraph α β).Walk (.inl a) (.inl a') :=
          Walk.cons (v := Sum.inr b₀) (by simp) (Walk.cons (by simp) Walk.nil)
        simpa [w] using edist_le w
      · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by decide)
      · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by decide)
      · obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
        let w : (completeBipartiteGraph α β).Walk (.inr b) (.inr b') :=
          Walk.cons (v := Sum.inl a₀) (by simp) (Walk.cons (by simp) Walk.nil)
        simpa [w] using edist_le w
    have hle : (completeBipartiteGraph α β).ediam ≤ 2 := ediam_le_of_edist_le hadj
    obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
    have hge : (2 : ℕ∞) ≤ (completeBipartiteGraph α β).ediam := by
      have hlt : 1 < (completeBipartiteGraph α β).edist (.inl a₀) (.inl a₁) := by
        by_contra! h
        rw [edist_le_one_iff_adj_or_eq] at h
        simp [ha] at h
      exact (Order.add_one_le_of_lt hlt).trans edist_le_ediam
    have heq : (completeBipartiteGraph α β).ediam = (2 : ℕ) := le_antisymm hle hge
    rw [diam, heq]
    rfl
  egirth_eq := by
    let c := CompleteBipartiteGraph.bicoloring α β
    have hge : ((2 * 2 : ℕ) : ℕ∞) ≤ (completeBipartiteGraph α β).egirth := by
      rw [le_egirth]
      intro u w hw
      have hev : Even w.length := (c.even_length_iff_congr w).mpr Iff.rfl
      have h3 : 3 ≤ w.length := hw.three_le_length
      obtain ⟨k, hk⟩ := hev
      exact_mod_cast (by omega : 4 ≤ w.length)
    obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
    obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne β
    let p : (completeBipartiteGraph α β).Walk (.inr b₀) (.inl a₀) :=
      Walk.cons (v := Sum.inl a₁) (by simp)
        (Walk.cons (v := Sum.inr b₁) (by simp) (Walk.cons (by simp) Walk.nil))
    let w : (completeBipartiteGraph α β).Walk (.inl a₀) (.inl a₀) :=
      Walk.cons (v := Sum.inr b₀) (by simp) p
    have hcyc : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp only [p, Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
          and_true]
        simp [hb, ha.symm]
      · simp [p, ha, hb]
    have hle : (completeBipartiteGraph α β).egirth ≤ ((2 * 2 : ℕ) : ℕ∞) :=
      hcyc.egirth_le_length.trans (by simp [w, p])
    exact le_antisymm hle hge

/-- `CompleteBipartiteGraph.bicoloring α β` gives `completeBipartiteGraph α β` order
`(Fintype.card α - 1, Fintype.card β - 1)` when `α` and `β` are nonempty finite types. -/
theorem completeBipartiteGraph_hasOrder (α β : Type*) [Fintype α] [Fintype β]
    [∀ v, Fintype ((completeBipartiteGraph α β).neighborSet v)] [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).HasOrder (CompleteBipartiteGraph.bicoloring α β)
      (Fintype.card α - 1) (Fintype.card β - 1) := by
  intro v
  cases v with
  | inl a =>
    have hc : CompleteBipartiteGraph.bicoloring α β (.inl a) = false := rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte, ← card_neighborFinset_eq_degree]
    have hcard : ((completeBipartiteGraph α β).neighborFinset (.inl a)).card = Fintype.card β := by
      refine card_bij (fun w _ ↦ match w with | .inr b => b | .inl _ => Classical.arbitrary β)
        (fun _ _ ↦ mem_univ _) ?_ ?_
      · rintro (a₁ | b₁) h₁ (a₂ | b₂) h₂ heq
        · simp at h₁
        · simp at h₁
        · simp at h₂
        · simp only at heq; subst heq; rfl
      · intro b _
        exact ⟨.inr b, by simp, rfl⟩
    rw [hcard, Nat.sub_add_cancel Fintype.card_pos]
  | inr b =>
    have hc : CompleteBipartiteGraph.bicoloring α β (.inr b) = true := rfl
    simp only [hc, ↓reduceIte, ← card_neighborFinset_eq_degree]
    have hcard : ((completeBipartiteGraph α β).neighborFinset (.inr b)).card = Fintype.card α := by
      refine card_bij (fun w _ ↦ match w with | .inl a => a | .inr _ => Classical.arbitrary α)
        (fun _ _ ↦ mem_univ _) ?_ ?_
      · rintro (a₁ | b₁) h₁ (a₂ | b₂) h₂ heq
        · simp only at heq; subst heq; rfl
        · simp at h₂
        · simp at h₁
        · simp at h₁
      · intro a _
        exact ⟨.inl a, by simp, rfl⟩
    rw [hcard, Nat.sub_add_cancel Fintype.card_pos]

end CompleteBipartiteGraph

end SimpleGraph
