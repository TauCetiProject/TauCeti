/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.AssociationScheme
public import TauCeti.Combinatorics.SimpleGraph.DistanceGraph

/-!
# Smith's theorem on imprimitive distance-regular graphs

The *distance-`i` graph* `G.distanceGraph i` of a graph `G` joins two distinct vertices when they
are at distance `i` in `G`. A graph is *antipodal* when two distinct vertices at distance `diam`
from a common vertex are at distance `diam` from each other; equivalently, being equal or at
distance `diam` is an equivalence relation.

A bipartite graph with an edge has a disconnected distance-`2` graph, since vertices at distance
`2` have the same colour; an antipodal graph of diameter at least `2` has a disconnected
distance-`diam` graph, since its walks stay in an antipodal class. **Smith's theorem** is the
converse for distance-regular graphs of degree at least `3`: if some distance-`i` graph with
`0 < i ≤ diam` is disconnected, the graph is bipartite or antipodal. The degree bound is needed:
the cycle `C_9` has diameter `4` and the disconnected distance-`3` graph `3 K_3`, but is neither
bipartite nor antipodal.

The distance graphs, antipodality and the two easy directions are in
`TauCeti.Combinatorics.SimpleGraph.DistanceGraph`.

## Main results

* `SimpleGraph.IsDistanceRegular.reachable_distanceGraph_congr`: in a distance-regular graph,
  reachability in the distance-`i` graph depends only on the distance.
* `SimpleGraph.IsDistanceRegular.exists_not_connected_distanceGraph_iff`: **Smith's theorem**.

## Implementation notes

The proof is an intersection-number argument along the lines of [BCN, Theorem 4.2.1] and
[BVM, Theorem 1.2.2]. In a distance-regular graph, whether two vertices
are joined by a walk in the distance-`i` graph depends only on their distance
(`SimpleGraph.IsDistanceRegular.reachable_distanceGraph_congr`); so the components of a
disconnected distance-`i` graph are the classes of an equivalence relation `R` that is a union of
distance classes, none of which contains an edge. If `R` contains no pair at distance `2`, two
distinct `R`-related vertices have no common neighbour; for a distance `0 < h < diam` occurring in
`R` this gives `a_h = 0`, `b_(h-1) ≤ 1` and `c_(h+1) ≤ 1`, so `k = a_h + b_h + c_h ≤ 2`. Hence
only the diameter occurs, and the graph is antipodal. If `R` contains the pairs at distance `2`,
it contains exactly the pairs at even distance; when `diam ≥ 3` this forbids triangles, and the
parity of the distance from a fixed vertex is a proper `2`-colouring. When `diam = 2` the graph is
again antipodal.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, Theorem 4.2.1.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.3,
  p. 178.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Theorem 1.2.2, p. 20.
* D. H. Smith, *Primitive and imprimitive graphs*, Quart. J. Math. Oxford (2) 22 (1971),
  551–557.

Distance-regular graphs were formalized before in PaperLib
(`Combinatorics/DistanceRegular/Defs.lean`, google-deepmind/formal-papers).
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If the distance-`i` graph joins no two vertices at distance `1` or `2`, two vertices joined in
it with a common neighbour are equal. -/
private theorem eq_of_reachable_of_adj_of_adj {i : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (h2 : ∀ x y, G.dist x y = 2 → ¬(G.distanceGraph i).Reachable x y) {u v w : V}
    (huv : (G.distanceGraph i).Reachable u v) (hu : G.Adj u w) (hv : G.Adj v w) : u = v := by
  by_contra hne
  by_cases hadj : G.Adj u v
  · exact h1 u v hadj huv
  have hlt := (hu.reachable.trans hv.symm.reachable).one_lt_dist_of_ne_of_not_adj hne hadj
  have hle := hu.dist_le_two hv.symm
  exact h2 u v (by omega) huv

/-- If the distance-`i` graph joins all pairs at distance `2`, it joins all pairs at even
distance. -/
private theorem Connected.reachable_of_dist_eq_two_mul (hG : G.Connected) {i : ℕ}
    (hP2 : ∀ x y, G.dist x y = 2 → (G.distanceGraph i).Reachable x y) (m : ℕ) {x y : V}
    (hxy : G.dist x y = 2 * m) : (G.distanceGraph i).Reachable x y := by
  induction m generalizing x with
  | zero =>
    rw [Nat.mul_zero, (hG.preconnected x y).dist_eq_zero_iff] at hxy
    rw [hxy]
  | succ m ih =>
    obtain ⟨u, hxu, huy⟩ := exists_adj_dist_eq (show G.dist x y = (2 * m + 1) + 1 by omega)
    obtain ⟨u', huu', hu'y⟩ := exists_adj_dist_eq huy
    have hle := hxu.dist_le_two huu'
    have htri := hG.dist_triangle (u := x) (v := u') (w := y)
    exact (hP2 x u' (by omega)).trans (ih hu'y)

/-- If the distance-`i` graph joins all pairs at distance `2` but no adjacent vertices, it joins
no pair at odd distance. -/
private theorem Connected.not_reachable_of_dist_eq_two_mul_add_one (hG : G.Connected) {i : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (hP2 : ∀ x y, G.dist x y = 2 → (G.distanceGraph i).Reachable x y) (m : ℕ) {x y : V}
    (hxy : G.dist x y = 2 * m + 1) : ¬(G.distanceGraph i).Reachable x y := fun hr ↦ by
  obtain ⟨u, hxu, huy⟩ := exists_adj_dist_eq hxy
  exact h1 x u hxu (hr.trans (hG.reachable_of_dist_eq_two_mul hP2 m huy).symm)

/-- With `h1` and `hP2`, a triangle through the edge `m - t` is impossible as soon as some `x` at
distance `2` from `m` is at distance at least `3` from `t`. -/
private theorem Connected.false_of_triangle_aux (hG : G.Connected) {i : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (hP2 : ∀ x y, G.dist x y = 2 → (G.distanceGraph i).Reachable x y)
    {x m t c : V} (hxm : G.dist x m = 2) (hxt : 3 ≤ G.dist x t) (hmt : G.Adj m t)
    (hmc : G.Adj m c) (htc : G.Adj t c) : False := by
  have hmt' := hmt
  have tri (a b d : V) := hG.dist_triangle (u := a) (v := b) (w := d)
  obtain ⟨p, hxp, hpm⟩ := exists_adj_dist_eq (show G.dist x m = 1 + 1 by omega)
  have hpm' := dist_eq_one_iff_adj.1 hpm
  have hpt : G.dist p t = 2 := by
    have e1 := tri x p t
    have e2 := hpm'.dist_le_two hmt
    have e3 : ¬G.Adj p t := by
      intro h
      have e4 := tri x p t
      rw [dist_eq_one_iff_adj.2 hxp, dist_eq_one_iff_adj.2 h] at e4
      omega
    have e5 : p ≠ t := by
      rintro rfl
      rw [dist_eq_one_iff_adj.2 hxp] at hxt
      omega
    have e6 := (hG.preconnected p t).one_lt_dist_of_ne_of_not_adj e5 e3
    omega
  have hm (v : V) (hmv : G.Adj m v) : (G.distanceGraph i).Reachable v t := by
    rcases hmv.diff_dist_adj (u := x) with h | h | h
    · exact absurd ((hP2 x m hxm).symm.trans (hP2 x v (h.trans hxm))) (h1 m v hmv)
    · have := tri x p v
      rw [dist_eq_one_iff_adj.2 hxp, dist_comm (u := p)] at this
      exact (hP2 v p (le_antisymm (hmv.symm.dist_le_two hpm'.symm) (by omega))).trans
        (hP2 p t hpt)
    · have := tri x v t
      exact hP2 v t (le_antisymm (hmv.symm.dist_le_two hmt') (by omega))
  exact h1 t c htc ((hm t hmt).trans (hm c hmc).symm)

namespace IsDistanceRegular

variable [Fintype V] [DecidableRel G.Adj] (hG : G.IsDistanceRegular)
include hG

/-- One direction of `SimpleGraph.IsDistanceRegular.reachable_distanceGraph_congr`, by induction
on the walk. -/
private theorem reachable_distanceGraph_of_dist_eq_dist {i : ℕ} {x y x' y' : V}
    (hr : (G.distanceGraph i).Reachable x y) (h : G.dist x y = G.dist x' y') :
    (G.distanceGraph i).Reachable x' y' := by
  obtain ⟨p⟩ := hr
  induction p generalizing x' with
  | nil =>
    rw [dist_self, eq_comm, (hG.connected.preconnected x' y').dist_eq_zero_iff] at h
    rw [h]
  | @cons u v w ha p ih =>
    rw [distanceGraph_adj] at ha
    obtain ⟨z, hz, hzy⟩ := hG.exists_dist_eq_and_dist_eq_of_dist_eq h ⟨v, ha.2, rfl⟩
    have hne : x' ≠ z := by
      rintro rfl
      rw [dist_self] at hz
      exact ha.1 (((hG.connected.preconnected u v).dist_eq_zero_iff).1 (by omega))
    exact (Adj.reachable (distanceGraph_adj.2 ⟨hne, hz⟩)).trans (ih hzy.symm)

/-- In a distance-regular graph, whether `y` can be reached from `x` in the distance-`i` graph
depends only on the distance of `x` and `y`. -/
theorem reachable_distanceGraph_congr (i : ℕ) {x y x' y' : V} (h : G.dist x y = G.dist x' y') :
    (G.distanceGraph i).Reachable x y ↔ (G.distanceGraph i).Reachable x' y' :=
  ⟨fun hr ↦ hG.reachable_distanceGraph_of_dist_eq_dist hr h,
    fun hr ↦ hG.reachable_distanceGraph_of_dist_eq_dist hr h.symm⟩

/-- If the distance-`i` graph joins no two vertices at distance `1` or `2` but joins all pairs at
some distance `0 < h < diam`, then `a_h = 0`, `b_(h-1) ≤ 1` and `c_(h+1) ≤ 1`, so the degree
`a_h + b_h + c_h` is at most `2`. -/
private theorem intersectionB_zero_le_two {i h : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (h2 : ∀ x y, G.dist x y = 2 → ¬(G.distanceGraph i).Reachable x y) (hh : 0 < h)
    (hhd : h < G.diam) (hP : ∀ x y, G.dist x y = h → (G.distanceGraph i).Reachable x y) :
    G.intersectionB 0 ≤ 2 := by
  have ha : G.intersectionA h ≤ 0 := by
    refine (intersectionA_def G h).trans_le (intersectionCount_le_iff.2 fun x y hxy ↦ ?_)
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ ⟨hz, hxz⟩ ↦ ?_)).le
    exact h1 y z hz ((hP x y hxy).symm.trans (hP x z hxz))
  -- two distinct vertices at distance `h` from `x` have no common neighbour
  have hcount (x w : V) : #{z | G.Adj w z ∧ G.dist x z = h} ≤ 1 := by
    refine card_le_one.2 fun z hz z' hz' ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hz hz'
    exact eq_of_reachable_of_adj_of_adj h1 h2 ((hP x z hz.2).symm.trans (hP x z' hz'.2))
      hz.1.symm hz'.1.symm
  have hc : G.intersectionC (h + 1) ≤ 1 := by
    rw [intersectionC_def, Nat.add_sub_cancel]
    exact intersectionCount_le_iff.2 fun x w _ ↦ hcount x w
  have hb : G.intersectionB (h - 1) ≤ 1 := by
    rw [intersectionB_def, Nat.sub_add_cancel hh]
    exact intersectionCount_le_iff.2 fun x w _ ↦ hcount x w
  have hb' := hG.intersectionB_antitone (Nat.sub_le h 1)
  have hc' : G.intersectionC h ≤ G.intersectionC (h + 1) :=
    hG.intersectionC_monotoneOn (Set.mem_Iic.2 hhd.le) (Set.mem_Iic.2 hhd) (Nat.le_succ h)
  have hsum := hG.intersectionA_add_intersectionB_add_intersectionC hhd.le
  omega

/-- If the distance-`i` graph joins all pairs at distance `2` but no adjacent vertices, and the
diameter is at least `3`, then `a_1 = 0`: the neighbours of the middle vertex `m` of a geodesic
`x, p, m, t` are all joined to `t`, so no two of them are adjacent. -/
private theorem intersectionA_one_eq_zero {i : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (hP2 : ∀ x y, G.dist x y = 2 → (G.distanceGraph i).Reachable x y) (hd : 3 ≤ G.diam) :
    G.intersectionA 1 = 0 := by
  have := hG.connected.nonempty
  have tri (a b c : V) := hG.connected.dist_triangle (u := a) (v := b) (w := c)
  obtain ⟨x, t, hxt⟩ := exists_dist_eq_of_le_diam hd
  obtain ⟨p, hxp, hpt⟩ := exists_adj_dist_eq (show G.dist x t = 2 + 1 by omega)
  obtain ⟨m, hpm, hmt⟩ := exists_adj_dist_eq hpt
  have hmt' := dist_eq_one_iff_adj.1 hmt
  have hxm : G.dist x m = 2 := le_antisymm (hxp.dist_le_two hpm) (by have := tri x m t; omega)
  have hm (v : V) (hmv : G.Adj m v) : (G.distanceGraph i).Reachable v t := by
    rcases hmv.diff_dist_adj (u := x) with h | h | h
    · exact absurd ((hP2 x m hxm).symm.trans (hP2 x v (h.trans hxm))) (h1 m v hmv)
    · have := tri x p v
      rw [dist_eq_one_iff_adj.2 hxp, dist_comm (u := p)] at this
      exact (hP2 v p (le_antisymm (hmv.symm.dist_le_two hpm.symm) (by omega))).trans (hP2 p t hpt)
    · have := tri x v t
      exact hP2 v t (le_antisymm (hmv.symm.dist_le_two hmt') (by omega))
  have ha := hG.card_adj_dist_eq_intersectionA m t
  rw [hmt] at ha
  rw [← ha, card_eq_zero, filter_eq_empty_iff]
  exact fun z _ ⟨htz, hmz⟩ ↦ h1 t z htz ((hm t hmt').trans (hm z (dist_eq_one_iff_adj.1 hmz)).symm)

/-- If the distance-`i` graph joins all pairs at distance `2` but no adjacent vertices, and the
diameter is at least `3`, then adjacent vertices are at different distances from every vertex. -/
private theorem dist_ne_dist_of_adj {i : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (hP2 : ∀ x y, G.dist x y = 2 → (G.distanceGraph i).Reachable x y) (hd : 3 ≤ G.diam)
    (x : V) {y z : V} (hyz : G.Adj y z) : G.dist x y ≠ G.dist x z := by
  intro heq
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (G.dist x y)
  · exact h1 y z hyz ((hG.connected.reachable_of_dist_eq_two_mul hP2 m hm).symm.trans
      (hG.connected.reachable_of_dist_eq_two_mul hP2 m (heq ▸ hm)))
  -- `y` has a neighbour `u` at even distance from `x`; then `u` is adjacent to `z`, making a
  -- triangle, or at distance `2` from `z`, putting `z` at even distance from `x`
  obtain ⟨u, huy, hxu⟩ := exists_adj_dist_add_one_eq (G := G) (x := x) (v := y) (by omega)
  have hux := hG.connected.reachable_of_dist_eq_two_mul hP2 m (show G.dist x u = 2 * m by omega)
  by_cases huz : G.Adj u z
  · have ha := hG.card_adj_dist_eq_intersectionA u y
    rw [dist_eq_one_iff_adj.2 huy, hG.intersectionA_one_eq_zero h1 hP2 hd, card_eq_zero,
      filter_eq_empty_iff] at ha
    exact ha (mem_univ z) ⟨hyz, dist_eq_one_iff_adj.2 huz⟩
  have hne : u ≠ z := by
    rintro rfl
    omega
  have hlt := (hG.connected.preconnected u z).one_lt_dist_of_ne_of_not_adj hne huz
  have hle := huy.dist_le_two hyz
  exact hG.connected.not_reachable_of_dist_eq_two_mul_add_one h1 hP2 m (heq ▸ hm)
    (hux.trans (hP2 u z (by omega)))

/-- If the distance-`i` graph joins all pairs at distance `2` but no adjacent vertices, and the
diameter is at least `3`, the parity of the distance from a fixed vertex is a `2`-colouring. -/
private theorem colorable_two {i : ℕ}
    (h1 : ∀ x y, G.Adj x y → ¬(G.distanceGraph i).Reachable x y)
    (hP2 : ∀ x y, G.dist x y = 2 → (G.distanceGraph i).Reachable x y) (hd : 3 ≤ G.diam) :
    G.Colorable 2 := by
  obtain ⟨x⟩ := hG.connected.nonempty
  refine ⟨Coloring.mk (fun v ↦ ⟨G.dist x v % 2, Nat.mod_lt _ two_pos⟩) fun {y z} hyz ↦ ?_⟩
  have hne := hG.dist_ne_dist_of_adj h1 hP2 hd x hyz
  simp only [ne_eq, Fin.mk.injEq]
  rcases hyz.diff_dist_adj (u := x) with h | h | h <;> omega

/-- The forward direction of Smith's theorem. -/
private theorem colorable_two_or_isAntipodal {i : ℕ} (hk : 3 ≤ G.intersectionB 0) (hi0 : 0 < i)
    (hid : i ≤ G.diam) (hi : ¬(G.distanceGraph i).Connected) :
    G.Colorable 2 ∨ G.IsAntipodal := by
  have := hG.connected.nonempty
  have hdiam (x y : V) : G.dist x y ≤ G.diam := dist_le_diam hG.ediam_ne_top
  -- the pairs joined in the distance-`i` graph form a union of distance classes
  have hP {x y : V} (hr : (G.distanceGraph i).Reachable x y) (x' y' : V)
      (h : G.dist x' y' = G.dist x y) : (G.distanceGraph i).Reachable x' y' :=
    (hG.reachable_distanceGraph_congr i h.symm).1 hr
  -- no edge of `G` is joined, otherwise the distance-`i` graph would be connected
  have h1 (x y : V) (hxy : G.Adj x y) : ¬(G.distanceGraph i).Reachable x y := fun hr ↦
    hi ⟨fun u v ↦ Relation.reflTransGen_le_of_equivalence_of_le
      (reachable_is_equivalence _)
      (fun a b hab ↦ hP hr a b (by rw [dist_eq_one_iff_adj.2 hab, dist_eq_one_iff_adj.2 hxy]))
      u v ((reachable_iff_reflTransGen u v).1 (hG.connected.preconnected u v))⟩
  -- if only the diameter occurs as a distance of distinct joined vertices, `G` is antipodal
  have hanti (hR : ∀ x y, x ≠ y → (G.distanceGraph i).Reachable x y → G.dist x y = G.diam) :
      G.IsAntipodal := by
    obtain ⟨x₀, y₀, h₀⟩ := exists_dist_eq_of_le_diam hid
    have hne : x₀ ≠ y₀ := by
      rintro rfl
      rw [dist_self] at h₀
      omega
    have hi' : i = G.diam := h₀ ▸ hR x₀ y₀ hne (reachable_distanceGraph_of_dist_eq h₀)
    refine isAntipodal_def.2 fun x y z hxy hxz hyz ↦ ?_
    exact hR y z hyz ((reachable_distanceGraph_of_dist_eq (hxy.trans hi'.symm)).symm.trans
      (reachable_distanceGraph_of_dist_eq (hxz.trans hi'.symm)))
  by_cases h2 : ∀ x y, G.dist x y = 2 → ¬(G.distanceGraph i).Reachable x y
  · refine Or.inr (hanti fun x y hxy hr ↦ ?_)
    have hpos := (hG.connected.preconnected x y).pos_dist_of_ne hxy
    by_contra hlt
    have := hG.intersectionB_zero_le_two h1 h2 hpos (lt_of_le_of_ne (hdiam x y) hlt)
      fun x' y' h ↦ hP hr x' y' h
    omega
  push Not at h2
  obtain ⟨x₂, y₂, hxy₂, hr₂⟩ := h2
  have hP2 (x y : V) (h : G.dist x y = 2) : (G.distanceGraph i).Reachable x y :=
    hP hr₂ x y (h.trans hxy₂.symm)
  rcases (show G.diam = 2 ∨ 3 ≤ G.diam by have := hdiam x₂ y₂; omega) with hd | hd
  · refine Or.inr (hanti fun x y hxy hr ↦ ?_)
    have hpos := (hG.connected.preconnected x y).pos_dist_of_ne hxy
    have h1' : G.dist x y ≠ 1 := fun h ↦ h1 x y (dist_eq_one_iff_adj.1 h) hr
    have := hdiam x y
    omega
  · exact Or.inl (hG.colorable_two h1 hP2 hd)

/-- **Smith's theorem.** A distance-regular graph of diameter at least `2` and degree at least
`3` has a disconnected distance-`i` graph for some `0 < i ≤ diam` exactly when it is bipartite or
antipodal. -/
theorem exists_not_connected_distanceGraph_iff (hd : 2 ≤ G.diam) (hk : 3 ≤ G.intersectionB 0) :
    (∃ i, 0 < i ∧ i ≤ G.diam ∧ ¬(G.distanceGraph i).Connected) ↔
      G.Colorable 2 ∨ G.IsAntipodal := by
  refine ⟨fun ⟨i, hi0, hid, hi⟩ ↦ hG.colorable_two_or_isAntipodal hk hi0 hid hi, ?_⟩
  rintro (h | h)
  · have := hG.connected.nonempty
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam (G := G) (i := 1) (by omega)
    exact ⟨2, two_pos, hd, h.not_connected_distanceGraph_two
      (ne_bot_iff_exists_adj.2 ⟨x, y, dist_eq_one_iff_adj.1 hxy⟩)⟩
  · exact ⟨G.diam, by omega, le_rfl, h.not_connected_distanceGraph_diam hd⟩

end IsDistanceRegular

end SimpleGraph
