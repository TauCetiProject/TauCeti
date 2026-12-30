/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Basic
import TauCeti.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Thick generalized polygons have an order

Two vertices of a generalized `m`-gon are opposite when they are at distance `m`. Opposite vertices
have the same degree, and two neighbours of a vertex of degree at least `3` have a common opposite
vertex. So in a thick generalized polygon, in which every vertex has degree at least `3`, the degree
of a vertex depends only on its colour.

## Main definitions

* `SimpleGraph.IsThick G`: every vertex of `G` has degree at least `3`.

## Main results

* `SimpleGraph.HasOrder.isThick`: a graph of order `(s, t)` with `s, t ≥ 2` is thick.
* `SimpleGraph.IsGeneralizedPolygon.dist_add_one_eq_of_adj`: the neighbours of a vertex opposite
  `x` are at distance `m - 1` from `x`.
* `SimpleGraph.IsGeneralizedPolygon.degree_eq_of_dist_eq`: opposite vertices have the same degree.
* `SimpleGraph.IsGeneralizedPolygon.degree_eq_of_adj_of_adj`: two neighbours of a vertex of degree
  at least `3` have the same degree.
* `SimpleGraph.IsGeneralizedPolygon.eq_of_hasOrder_of_odd`: an order `(s, t)` of a generalized
  `m`-gon with `m` odd has `s = t`.
* `SimpleGraph.IsGeneralizedPolygon.exists_hasOrder`: a thick generalized `m`-gon has an order
  `(s, t)`, with `s = t` when `m` is odd.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Proposition 9.6.1 (ii),
  p. 130.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- A graph is **thick** when every vertex has degree at least `3`. -/
def IsThick [G.LocallyFinite] : Prop :=
  ∀ v, 3 ≤ G.degree v

/-- A graph is thick if and only if every vertex has degree at least `3`. -/
theorem isThick_iff [G.LocallyFinite] : G.IsThick ↔ ∀ v, 3 ≤ G.degree v :=
  Iff.rfl

/-- A graph with a colouring of order `(s, t)`, `s, t ≥ 2`, is thick. -/
theorem HasOrder.isThick [G.LocallyFinite] {c : G.Coloring Bool} {s t : ℕ} (h : G.HasOrder c s t)
    (hs : 2 ≤ s) (ht : 2 ≤ t) : G.IsThick :=
  isThick_iff.2 fun v ↦ by rw [hasOrder_iff.1 h v]; split <;> omega

namespace IsGeneralizedPolygon

variable {m : ℕ} {x y z L p u w : V}

/-- In a generalized `m`-gon, the neighbours of a vertex opposite `x` are at distance `m - 1`
from `x`. -/
theorem dist_add_one_eq_of_adj (hP : G.IsGeneralizedPolygon m) (hxy : G.dist x y = m)
    (h : G.Adj y z) : G.dist x z + 1 = m := by
  have hne := hP.colorable.dist_ne_of_adj h (hP.connected.preconnected x y)
  have hle := hP.dist_le x z
  have hm := hP.two_le
  have := h.diff_dist_adj (u := x)
  omega

/-- Let `L` be at distance `m - 1` from `x` in a generalized `m`-gon, and let `p` be a neighbour of
`L` one step closer to `x`. Every other neighbour of `L` is opposite `x`. -/
private lemma dist_eq_of_adj_of_ne (hP : G.IsGeneralizedPolygon m) (hL : G.dist x L + 1 = m)
    (hp : G.Adj L p) (hxp : G.dist x p + 1 = G.dist x L) (hu : G.Adj L u) (hup : u ≠ p) :
    G.dist x u = m := by
  have hne := hP.colorable.dist_ne_of_adj hu (hP.connected.preconnected x L)
  have hu' : G.dist x u + 1 ≠ G.dist x L := fun h ↦
    hup (eq_of_adj_of_dist_add_one_eq hu.symm hp.symm h hxp (hP.two_mul_lt_egirth (by omega)))
  have := hu.diff_dist_adj (u := x)
  omega

/-- If `x` and `y` are opposite vertices of a generalized `m`-gon, then every neighbour of `x` is
at distance `m - 2` from exactly one neighbour of `y`. -/
private lemma existsUnique_adj_dist_add_two_eq (hP : G.IsGeneralizedPolygon m)
    (hxy : G.dist x y = m) (hz : G.Adj x z) : ∃! w, G.Adj y w ∧ G.dist z w + 2 = m := by
  have hzy := hP.dist_add_one_eq_of_adj (by rwa [dist_comm]) hz
  rw [dist_comm] at hzy
  have hm := hP.two_le
  obtain ⟨w, hw, hzw⟩ := exists_adj_dist_add_one_eq (G := G) (x := z) (v := y) (by omega)
  refine ⟨w, ⟨hw.symm, by omega⟩, fun w' hw' ↦ ?_⟩
  exact eq_of_adj_of_dist_add_one_eq hw'.1.symm hw (by omega) hzw (hP.two_mul_lt_egirth (by omega))

/-- The neighbourhoods of two opposite vertices of a generalized `m`-gon are in bijection. -/
private lemma nonempty_neighborSet_equiv (hP : G.IsGeneralizedPolygon m) (hxy : G.dist x y = m) :
    Nonempty (G.neighborSet x ≃ G.neighborSet y) := by
  have hyx : G.dist y x = m := by rwa [dist_comm]
  -- Map a neighbour of `x` to the neighbour of `y` at distance `m - 2` from it.
  choose f hf using fun z : G.neighborSet x ↦
    (hP.existsUnique_adj_dist_add_two_eq hxy z.property).exists
  refine ⟨Equiv.ofBijective (fun z ↦ ⟨f z, (hf z).1⟩) ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩⟩
  · have hfab : f a = f b := congrArg Subtype.val hab
    refine Subtype.ext ((hP.existsUnique_adj_dist_add_two_eq hyx (hf a).1).unique
      ⟨a.property, ?_⟩ ⟨b.property, ?_⟩)
    · rw [dist_comm]; exact (hf a).2
    · rw [dist_comm, hfab]; exact (hf b).2
  · obtain ⟨z, ⟨hz, hwz⟩, -⟩ := hP.existsUnique_adj_dist_add_two_eq hyx w.property
    rw [dist_comm] at hwz
    exact ⟨⟨z, hz⟩, Subtype.ext ((hP.existsUnique_adj_dist_add_two_eq hxy hz).unique
      (hf ⟨z, hz⟩) ⟨w.property, hwz⟩)⟩

/-- Opposite vertices of a generalized `m`-gon, that is, vertices at distance `m`, have the same
degree. -/
theorem degree_eq_of_dist_eq (hP : G.IsGeneralizedPolygon m) [Fintype (G.neighborSet x)]
    [Fintype (G.neighborSet y)] (hxy : G.dist x y = m) : G.degree x = G.degree y := by
  obtain ⟨e⟩ := hP.nonempty_neighborSet_equiv hxy
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, Fintype.card_congr e]

/-- Two neighbours `u` and `w` of a vertex `L` of degree at least `3` in a generalized polygon have
the same degree. -/
theorem degree_eq_of_adj_of_adj (hP : G.IsGeneralizedPolygon m) [Fintype (G.neighborSet L)]
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet w)] (hL : 3 ≤ G.degree L)
    (hu : G.Adj L u) (hw : G.Adj L w) : G.degree u = G.degree w := by
  classical
  obtain ⟨p, hp, hpuw⟩ : ∃ p ∈ G.neighborFinset L, p ∉ ({u, w} : Finset V) :=
    exists_mem_notMem_of_card_lt_card (by
      rw [card_neighborFinset_eq_degree]
      exact card_le_two.trans_lt hL)
  rw [mem_neighborFinset] at hp
  simp only [mem_insert, mem_singleton, not_or] at hpuw
  -- The neighbour `z` closest to `p` of a vertex opposite `L` is opposite `u` and `w`.
  obtain ⟨y, hy⟩ := hP.exists_dist_eq L
  obtain ⟨z, ⟨hyz, hpz⟩, -⟩ := hP.existsUnique_adj_dist_add_two_eq hy hp
  have hLz := hP.dist_add_one_eq_of_adj hy hyz
  rw [dist_comm] at hpz hLz
  have hopp {v : V} (hv : G.Adj L v) (hvp : v ≠ p) : G.dist z v = m :=
    hP.dist_eq_of_adj_of_ne hLz hp (by omega) hv hvp
  obtain ⟨e⟩ := hP.nonempty_neighborSet_equiv (hopp hu (Ne.symm hpuw.1))
  obtain ⟨e'⟩ := hP.nonempty_neighborSet_equiv (hopp hw (Ne.symm hpuw.2))
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (e.symm.trans e')]

/-- An order `(s, t)` of a generalized `m`-gon with `m` odd has `s = t`: opposite vertices have the
same degree and different colours. -/
theorem eq_of_hasOrder_of_odd [G.LocallyFinite] (hP : G.IsGeneralizedPolygon m)
    {c : G.Coloring Bool} {s t : ℕ} (hc : G.HasOrder c s t) (hm : Odd m) : s = t := by
  obtain ⟨x⟩ := hP.connected.nonempty
  obtain ⟨y, hy⟩ := hP.exists_dist_eq x
  have hxy : c x ≠ c y := fun h ↦ Nat.not_even_iff_odd.2 hm <| by
    rw [← hy, c.even_dist_iff (hP.connected.preconnected x y), h]
  have h := hP.degree_eq_of_dist_eq hy
  rw [hasOrder_iff.1 hc, hasOrder_iff.1 hc, Bool.eq_not.2 hxy.symm] at h
  cases hx : c x <;> simp_all

/-- **Thick generalized polygons have an order.** For each colouring, a thick generalized `m`-gon
has an order `(s, t)`, with `s = t` when `m` is odd. -/
theorem exists_hasOrder [G.LocallyFinite] (hP : G.IsGeneralizedPolygon m) (hT : G.IsThick)
    (c : G.Coloring Bool) : ∃ s t, G.HasOrder c s t ∧ (Odd m → s = t) := by
  rw [isThick_iff] at hT
  have hcol {u v w : V} (huv : G.Adj v u) (hvw : G.Adj v w) : c u = c w :=
    (Bool.eq_not.2 (c.valid huv.symm)).trans (Bool.eq_not.2 (c.valid hvw.symm)).symm
  obtain ⟨x⟩ := hP.connected.nonempty
  obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).1 (by have := hT x; omega)
  -- Every vertex has the degree of `x` or of its neighbour `y`, according to its colour.
  let g (b : Bool) : ℕ := if b = c x then G.degree x else G.degree y
  have hdeg (v : V) : G.degree v = g (c v) ∧ ∀ w, G.Adj v w → G.degree w = g (c w) := by
    induction (reachable_iff_reflTransGen x v).1 (hP.connected.preconnected x v) with
    | refl =>
      refine ⟨by simp [g], fun w hw ↦ ?_⟩
      rw [hP.degree_eq_of_adj_of_adj (hT x) hw hxy]
      simp [g, (c.valid hw).symm]
    | tail _ huv ih =>
      refine ⟨ih.2 _ huv, fun w hw ↦ ?_⟩
      rw [hP.degree_eq_of_adj_of_adj (hT _) hw huv.symm, ih.1, hcol hw huv.symm]
  have hc : G.HasOrder c (g true - 1) (g false - 1) := hasOrder_iff.2 fun v ↦ by
    have h1 := (hdeg v).1
    have h3 := hT v
    have h : G.degree v = g (c v) - 1 + 1 := by omega
    rw [h]
    cases c v <;> simp
  exact ⟨_, _, hc, hP.eq_of_hasOrder_of_odd hc⟩

end IsGeneralizedPolygon

end SimpleGraph
