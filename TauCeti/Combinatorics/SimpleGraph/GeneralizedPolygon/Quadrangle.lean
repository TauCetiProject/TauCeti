/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.GeneralizedPolygon.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity

/-!
# Generalized quadrangles

A generalized quadrangle is a generalized `4`-gon: its incidence graph `G` is connected,
bipartite, of diameter `4` and girth `8`. Two distinct points are at distance `2` (collinear) or
`4`, and a point not on a line is collinear with exactly one point of the line. Counting with these
two facts shows that the point graph of a generalized quadrangle of order `(s, t)` is strongly
regular, which determines its spectrum, and Cameron's count of the points collinear with three
given points gives Higman's inequality.

## Main results

* `SimpleGraph.IsGeneralizedPolygon.isSRGWith_pointGraph`: the point graph of a generalized
  quadrangle of order `(s, t)` is strongly regular with parameters
  `((s + 1)(st + 1), s(t + 1), s − 1, t + 1)`.
* `SimpleGraph.IsGeneralizedPolygon.adjSpectrum_pointGraph`: `s + t` divides `st(s + 1)(t + 1)`
  and `s²(st + 1)`, and the point graph has spectrum `s(t + 1)` once, `s − 1`
  with multiplicity `st(s + 1)(t + 1)/(s + t)` and `−t − 1` with multiplicity
  `s²(st + 1)/(s + t)`.
* `SimpleGraph.IsGeneralizedPolygon.le_sq`: a generalized quadrangle of order `(s, t)` with
  `s > 1` has `t ≤ s²`.
* `SimpleGraph.IsGeneralizedPolygon.higman`: **Higman's inequality**, `t ≤ s²` and `s ≤ t²` for a
  generalized quadrangle of order `(s, t)` with `s, t > 1`.

## Implementation notes

Higman's inequality is proved by Cameron's argument: for two noncollinear points `x` and `y`, let
`T` be the `t + 1` points collinear with both and `W` the points collinear with neither. The
numbers `t_z` of points of `T` collinear with `z ∈ W` have sum `(t + 1) s (t - 1)` and sum of
squares `(t + 1) (t - 1) (s + t)`, and the Cauchy–Schwarz inequality between them reduces to
`t (t + 1) (t - 1) (s - 1) (s² - t) ≥ 0`. The inequality `s ≤ t²` is the same statement for the
dual quadrangle, whose colouring exchanges points and lines.

## References

* S. E. Payne and J. A. Thas, *Finite Generalized Quadrangles*, 2nd ed., EMS, 2009, 1.2.1–1.2.3
  (Cameron's proof of Higman's inequality).
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Theorem 9.6.2.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Lemmas 10.8.1–10.8.3.
-/

public section

open Finset TauCeti

namespace SimpleGraph.IsGeneralizedPolygon

variable {V : Type*} {G : SimpleGraph V} {c : G.Coloring Bool} {p q a b L M : V}

/-! ### Distances in a generalized quadrangle -/

/-- Twice `3` is less than the girth `8` of a generalized quadrangle. -/
private lemma two_mul_lt_egirth (hP : G.IsGeneralizedPolygon 4) {n : ℕ} (hn : n ≤ 3) :
    2 * (n : ℕ∞) < G.egirth := by
  rw [hP.egirth_eq]
  exact_mod_cast (by omega : 2 * n < 2 * 4)

/-- A point and a line of a generalized quadrangle that are not incident are at distance `3`. -/
private lemma dist_eq_three (hP : G.IsGeneralizedPolygon 4) (hc : c p ≠ c L) (h : ¬G.Adj p L) :
    G.dist p L = 3 := by
  have hodd : ¬Even (G.dist p L) := by
    rw [c.even_dist_iff (hP.connected.preconnected p L)]
    simpa using hc
  have h1 : G.dist p L ≠ 1 := fun h1 ↦ h (dist_eq_one_iff_adj.1 h1)
  have := hP.dist_le p L
  rw [Nat.even_iff] at hodd
  omega

/-- **The axiom of generalized quadrangles.** A point `p` not on a line `L` is at distance `2`
from at most one point of `L`. -/
private lemma eq_of_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (hc : c p ≠ c L)
    (hpL : ¬G.Adj p L) (ha : G.Adj a L) (hb : G.Adj b L) (hpa : G.dist p a = 2)
    (hpb : G.dist p b = 2) : a = b := by
  have h3 := dist_eq_three hP hc hpL
  exact eq_of_adj_of_dist_add_one_eq ha hb (by omega) (by omega)
    (h3 ▸ two_mul_lt_egirth hP le_rfl)

/-- Two vertices at distance `2` in a generalized quadrangle have exactly one common
neighbour. -/
private lemma eq_of_adj_of_adj (hP : G.IsGeneralizedPolygon 4) (hpq : G.dist p q = 2)
    (hpL : G.Adj p L) (hqL : G.Adj q L) (hpM : G.Adj p M) (hqM : G.Adj q M) : L = M :=
  eq_of_adj_of_dist_add_one_eq (x := p) hqL.symm hqM.symm
    (by rw [dist_eq_one_iff_adj.2 hpL, hpq]) (by rw [dist_eq_one_iff_adj.2 hpM, hpq])
    (hpq ▸ two_mul_lt_egirth hP (by omega))

/-- Two distinct neighbours of a vertex in a graph coloured by `Bool` are at distance `2`. -/
private lemma dist_eq_two_of_adj (c : G.Coloring Bool) (hpq : p ≠ q) (hpL : G.Adj p L)
    (hqL : G.Adj q L) : G.dist p q = 2 := by
  have hle : G.dist p q ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons hpL (Walk.cons hqL.symm Walk.nil))
  have h0 : G.dist p q ≠ 0 :=
    fun h ↦ hpq (((Walk.cons hpL (Walk.cons hqL.symm Walk.nil)).reachable).dist_eq_zero_iff.1 h)
  have h1 : G.dist p q ≠ 1 := fun h ↦ by
    have h1 := c.valid (dist_eq_one_iff_adj.1 h)
    have h2 := c.valid hpL
    have h3 := c.valid hqL
    revert h1 h2 h3
    cases c p <;> cases c q <;> cases c L <;> simp
  omega

/-- Two vertices at distance `2` have a common neighbour. -/
private lemma exists_adj_of_dist_eq_two (h : G.dist p q = 2) : ∃ L, G.Adj p L ∧ G.Adj q L := by
  obtain ⟨L, hpL, hLq⟩ := exists_adj_dist_eq (i := 1) h
  exact ⟨L, hpL, (dist_eq_one_iff_adj.1 hLq).symm⟩

/-- Vertices at distance `2` have the same colour. -/
private lemma color_eq_of_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (h : G.dist p q = 2) :
    c p = c q := by
  have := (c.even_dist_iff (hP.connected.preconnected p q)).1 (by rw [h]; decide)
  simpa using this

/-- Two distinct vertices of the same colour in a generalized quadrangle are at distance `2`
or `4`. -/
private lemma dist_eq_two_or_four (hP : G.IsGeneralizedPolygon 4) (hc : c p = c q)
    (hpq : p ≠ q) : G.dist p q = 2 ∨ G.dist p q = 4 := by
  have heven : Even (G.dist p q) := by
    rw [c.even_dist_iff (hP.connected.preconnected p q)]
    simp [hc]
  have h0 : G.dist p q ≠ 0 := fun h ↦ hpq ((hP.connected.preconnected p q).dist_eq_zero_iff.1 h)
  have := hP.dist_le p q
  rw [Nat.even_iff] at heven
  omega

/-- A vertex at distance `2` from two distinct points `a` and `b` of a line `L` lies on `L`. -/
private lemma adj_of_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (c : G.Coloring Bool)
    (hab : a ≠ b) (ha : G.Adj a L) (hb : G.Adj b L) (hpa : G.dist p a = 2) (hpb : G.dist p b = 2) :
    G.Adj p L := by
  by_contra hpL
  refine hab (eq_of_dist_eq_two hP (c := c) ?_ hpL ha hb hpa hpb)
  rw [color_eq_of_dist_eq_two hP hpa]
  exact c.valid ha

/-- If `a`, `b` and `q` are pairwise collinear and `p` is collinear with `a` and `b`, then `p` is
`q` or collinear with `q`: the points `a`, `b`, `q` and `p` lie on one line. -/
private lemma eq_or_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (c : G.Coloring Bool)
    (hab : G.dist a b = 2) (hqa : G.dist q a = 2) (hqb : G.dist q b = 2) (hpa : G.dist p a = 2)
    (hpb : G.dist p b = 2) : p = q ∨ G.dist p q = 2 := by
  obtain ⟨L, haL, hbL⟩ := exists_adj_of_dist_eq_two hab
  have hne : a ≠ b := by rintro rfl; simp at hab
  have hqL := adj_of_dist_eq_two hP c hne haL hbL hqa hqb
  have hpL := adj_of_dist_eq_two hP c hne haL hbL hpa hpb
  by_cases hpq : p = q
  · exact Or.inl hpq
  · exact Or.inr (dist_eq_two_of_adj c hpq hpL hqL)

/-- Two points collinear with both of two noncollinear points `a` and `b` are not collinear. -/
private lemma dist_ne_two (hP : G.IsGeneralizedPolygon 4) (c : G.Coloring Bool)
    (hab : G.dist a b = 4) (hpa : G.dist p a = 2) (hpb : G.dist p b = 2) (hqa : G.dist q a = 2)
    (hqb : G.dist q b = 2) : G.dist p q ≠ 2 := by
  intro hpq
  rw [dist_comm] at hpa hpb hqa hqb
  rcases eq_or_dist_eq_two hP c hpq hpa hqa hpb hqb with rfl | h
  · simp at hab
  · rw [dist_comm] at h
    omega

/-- A generalized quadrangle has a line. -/
private lemma exists_line (hP : G.IsGeneralizedPolygon 4) (c : G.Coloring Bool) :
    ∃ L, c L = true := by
  have hne : G ≠ ⊥ := by
    rintro rfl
    have := hP.egirth_eq
    simp at this
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hne
  have := c.valid huv
  cases hu : c u
  · exact ⟨v, by simpa [hu] using this.symm⟩
  · exact ⟨u, hu⟩

/-! ### Counting points -/

section Count

variable [Fintype V] [DecidableRel G.Adj] {s t : ℕ}

/-- A generalized quadrangle of order `(s, t)` has `s, t ≥ 1`: on a shortest path between two
vertices at distance `4`, the second and the third vertex each have two distinct neighbours. -/
private lemma one_le_order (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) :
    1 ≤ s ∧ 1 ≤ t := by
  classical
  obtain ⟨L, -⟩ := exists_line hP c
  have : Nonempty V := ⟨L⟩
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := (hP.connected.preconnected u v).exists_walk_length_eq_dist
  have hlen : p.length = 4 := by rw [hp, huv, hP.diam_eq]
  have h2 (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) : 2 ≤ G.degree (p.getVert i) := by
    rw [← card_neighborFinset_eq_degree]
    have ha := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at ha
    have hb := p.adj_getVert_succ (i := i) (by omega)
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
      have := p.dist_getVert_eq hp (i := i - 1) (j := i + 1) (by omega) (by omega)
      rw [h, SimpleGraph.dist_self] at this
      simp only [Nat.dist] at this
      omega
    rw [← card_pair hne]
    exact card_le_card (by simp [insert_subset_iff, ha.symm, hb])
  have h1 := h2 1 le_rfl (by omega)
  have h2' := h2 2 (by omega) (by omega)
  have hcol := c.valid (p.adj_getVert_succ (i := 1) (by omega))
  cases h : c (p.getVert 1)
  · rw [hc.degree_of_false h] at h1
    rw [hc.degree_of_true (by simpa [h] using hcol.symm)] at h2'
    omega
  · rw [hc.degree_of_true h] at h1
    rw [hc.degree_of_false (by simpa [h] using hcol.symm)] at h2'
    omega

/-- A point of a generalized quadrangle of order `(s, t)` is collinear with `s (t + 1)` further
points. -/
private lemma card_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hp : c p = false) : #{v | G.dist p v = 2} = s * (t + 1) := by
  classical
  have hset : ({v | G.dist p v = 2} : Finset V) =
      (G.neighborFinset p).biUnion fun L ↦ (G.neighborFinset L).erase p := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_neighborFinset, mem_erase]
    constructor
    · intro h
      obtain ⟨L, hpL, hvL⟩ := exists_adj_of_dist_eq_two h
      exact ⟨L, hpL, fun hvp ↦ by simp [hvp] at h, hvL.symm⟩
    · rintro ⟨L, hpL, hvp, hLv⟩
      exact dist_eq_two_of_adj c (Ne.symm hvp) hpL hLv.symm
  rw [hset, card_biUnion]
  · rw [sum_const_nat (m := s), card_neighborFinset_eq_degree, hc.degree_of_false hp, mul_comm]
    intro L hL
    rw [mem_neighborFinset] at hL
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hL.symm), card_neighborFinset_eq_degree,
      hc.degree_of_true (by simpa [hp] using (c.valid hL).symm)]
    simp
  · intro L hL M hM hLM
    simp only [coe_neighborFinset, mem_neighborSet] at hL hM
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvL hvM
    apply hLM
    simp only [mem_erase, mem_neighborFinset] at hvL hvM
    exact eq_of_adj_of_adj hP (dist_eq_two_of_adj c (Ne.symm hvL.1) hL hvL.2.symm) hL hvL.2.symm
      hM hvM.2.symm

/-- Two collinear points of a generalized quadrangle of order `(s, t)` are both collinear with
exactly `s - 1` further points: the other points of the line joining them. -/
private lemma card_inter_of_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hp : c p = false) (hpq : G.dist p q = 2) :
    #{v | G.dist p v = 2 ∧ G.dist q v = 2} = s - 1 := by
  classical
  obtain ⟨L, hpL, hqL⟩ := exists_adj_of_dist_eq_two hpq
  have hne : p ≠ q := by rintro rfl; simp at hpq
  have hset : ({v | G.dist p v = 2 ∧ G.dist q v = 2} : Finset V) =
      ((G.neighborFinset L).erase p).erase q := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hpv, hqv⟩
      refine ⟨fun h ↦ by simp [h] at hqv, fun h ↦ by simp [h] at hpv, ?_⟩
      exact (adj_of_dist_eq_two hP c hne hpL hqL (by rwa [dist_comm])
        (by rwa [dist_comm])).symm
    · rintro ⟨hvq, hvp, hLv⟩
      exact ⟨dist_eq_two_of_adj c (Ne.symm hvp) hpL hLv.symm,
        dist_eq_two_of_adj c (Ne.symm hvq) hqL hLv.symm⟩
  rw [hset, card_erase_of_mem (by simp [hne.symm, hqL.symm]),
    card_erase_of_mem (by simp [hpL.symm]), card_neighborFinset_eq_degree,
    hc.degree_of_true (by simpa [hp] using (c.valid hpL).symm)]
  omega

/-- Two noncollinear points of a generalized quadrangle of order `(s, t)` are both collinear with
exactly `t + 1` points: one on each line through either of them. -/
private lemma card_inter_of_dist_eq_four (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hq : c q = false) (hpq : G.dist p q = 4) :
    #{v | G.dist p v = 2 ∧ G.dist q v = 2} = t + 1 := by
  have hcpq : c p = c q := by
    have := (c.even_dist_iff (hP.connected.preconnected p q)).1 (by rw [hpq]; decide)
    simpa using this
  have key := card_mul_eq_card_mul (s := ({v | G.dist p v = 2 ∧ G.dist q v = 2} : Finset V))
    (t := G.neighborFinset q) (r := fun v L ↦ G.Adj v L) (m := 1) (n := 1) ?_ ?_
  · rwa [mul_one, mul_one, card_neighborFinset_eq_degree, hc.degree_of_false hq] at key
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨L, hqL, hvL⟩ := exists_adj_of_dist_eq_two hv.2
    refine card_eq_one.2 ⟨L, ?_⟩
    ext M
    simp only [bipartiteAbove, mem_filter, mem_neighborFinset, mem_singleton]
    exact ⟨fun ⟨hqM, hvM⟩ ↦ (eq_of_adj_of_adj hP hv.2 hqL hvL hqM hvM).symm,
      by rintro rfl; exact ⟨hqL, hvL⟩⟩
  · intro L hL
    rw [mem_neighborFinset] at hL
    have hcL : c p ≠ c L := hcpq ▸ c.valid hL
    have hpL : ¬G.Adj p L := fun h ↦ by
      have := SimpleGraph.dist_le (Walk.cons h (Walk.cons hL.symm Walk.nil))
      simp at this
      omega
    have h3 := dist_eq_three hP hcL hpL
    obtain ⟨u, huL, hpu⟩ := exists_adj_dist_add_one_eq (G := G) (x := p) (v := L) (by omega)
    have hpu2 : G.dist p u = 2 := by omega
    have huq : u ≠ q := by rintro rfl; omega
    refine card_eq_one.2 ⟨u, ?_⟩
    ext v
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨hpv, -⟩, hvL⟩
      exact eq_of_dist_eq_two hP hcL hpL hvL huL hpv hpu2
    · rintro rfl
      exact ⟨⟨hpu2, dist_eq_two_of_adj c huq.symm hL huL⟩, huL⟩

/-- Every point `p` of a generalized quadrangle has exactly one nearest point `a` on a line `L`:
either `p` itself, or the point of `L` collinear with `p`. -/
private lemma card_nearest_eq_one [DecidableEq V] (hP : G.IsGeneralizedPolygon 4)
    (hL : c L = true) (hp : c p = false) :
    #{a ∈ G.neighborFinset L | a = p ∨ (G.dist a p = 2 ∧ ¬G.Adj p L)} = 1 := by
  have hcp : c p ≠ c L := by simp [hp, hL]
  by_cases hpL : G.Adj p L
  · refine card_eq_one.2 ⟨p, ?_⟩
    ext a
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact h
      · exact absurd hpL h
    · rintro rfl
      exact ⟨hpL.symm, Or.inl rfl⟩
  · have h3 := dist_eq_three hP hcp hpL
    obtain ⟨u, huL, hpu⟩ := exists_adj_dist_add_one_eq (G := G) (x := p) (v := L) (by omega)
    refine card_eq_one.2 ⟨u, ?_⟩
    ext a
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨haL, rfl | ⟨hap, -⟩⟩
      · exact absurd haL.symm hpL
      · exact eq_of_dist_eq_two hP hcp hpL haL.symm huL (by rwa [dist_comm]) (by omega)
    · rintro rfl
      exact ⟨huL.symm, Or.inr ⟨by rw [dist_comm]; omega, hpL⟩⟩

/-- In a generalized quadrangle of order `(s, t)`, the points whose nearest point on a line `L`
is a given point `a` of `L` are `a` and the `st` points collinear with `a` off `L`. -/
private lemma card_nearest_preimage [DecidableEq V] (hP : G.IsGeneralizedPolygon 4)
    (hc : G.HasOrder c s t) (hL : c L = true) (ha : G.Adj L a) :
    #{p ∈ ({v | c v = false} : Finset V) | a = p ∨ (G.dist a p = 2 ∧ ¬G.Adj p L)} =
      s * t + 1 := by
  have hca : c a = false := by simpa [hL] using c.valid ha
  have hsub : (G.neighborFinset L).erase a ⊆ ({v | G.dist a v = 2} : Finset V) := fun v hv ↦ by
    simp only [mem_erase, mem_neighborFinset] at hv
    simpa using dist_eq_two_of_adj c (Ne.symm hv.1) ha.symm hv.2.symm
  have hset : {p ∈ ({v | c v = false} : Finset V) | a = p ∨ (G.dist a p = 2 ∧ ¬G.Adj p L)} =
      insert a (({v | G.dist a v = 2} : Finset V) \ (G.neighborFinset L).erase a) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_sdiff, mem_erase,
      mem_neighborFinset]
    constructor
    · rintro ⟨-, rfl | ⟨hav, hvL⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hav, fun h ↦ hvL h.2.symm⟩
    · rintro (rfl | ⟨hav, hvL⟩)
      · exact ⟨hca, Or.inl rfl⟩
      · refine ⟨(color_eq_of_dist_eq_two hP hav).symm.trans hca, Or.inr ⟨hav, fun h ↦ ?_⟩⟩
        exact hvL ⟨fun hva ↦ by simp [hva] at hav, h.symm⟩
  rw [hset, card_insert_of_notMem (by simp), card_sdiff_of_subset hsub,
    card_dist_eq_two hP hc hca, card_erase_of_mem (by simp [ha]),
    card_neighborFinset_eq_degree, hc.degree_of_true hL, mul_add, mul_one]
  omega

/-- A generalized quadrangle of order `(s, t)` has `(s + 1)(st + 1)` points. -/
private lemma card_points (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) :
    #{v | c v = false} = (s + 1) * (s * t + 1) := by
  classical
  obtain ⟨L, hL⟩ := exists_line hP c
  -- Double count the pairs of a point and its nearest point on `L`.
  have key := card_mul_eq_card_mul (s := ({v | c v = false} : Finset V))
    (t := G.neighborFinset L) (r := fun v a ↦ a = v ∨ (G.dist a v = 2 ∧ ¬G.Adj v L))
    (m := 1) (n := s * t + 1)
    (fun v hv ↦ card_nearest_eq_one hP hL (by simpa using hv))
    (fun a ha ↦ card_nearest_preimage hP hc hL ((mem_neighborFinset _ _ _).1 ha))
  rwa [mul_one, card_neighborFinset_eq_degree, hc.degree_of_true hL] at key

end Count

section Subtype

variable [Fintype V]

/-- Counting the points of a set inside the subtype of points. -/
private lemma card_filter_subtype {b : Bool} (f : V → Prop) [DecidablePred f]
    (hf : ∀ v, f v → c v = b) : #{y : {v // c v = b} | f y} = #{v | f v} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext v
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hv ↦ ⟨⟨v, hf v hv⟩, hv, rfl⟩⟩

/-- The common neighbours of two points in the point graph, counted in `G`. -/
private lemma card_commonNeighbors_pointGraph (hP : G.IsGeneralizedPolygon 4)
    (x y : {v // c v = false}) :
    Fintype.card ((G.pointGraph c false).commonNeighbors x y) =
      #{v | G.dist x v = 2 ∧ G.dist y v = 2} := by
  rw [← Set.toFinset_card, ← card_filter_subtype (c := c)
    (fun v ↦ G.dist x v = 2 ∧ G.dist y v = 2)
    (fun v hv ↦ (color_eq_of_dist_eq_two hP hv.1).symm.trans x.property)]
  congr 1
  ext z
  simp only [Set.mem_toFinset, mem_commonNeighbors, pointGraph_adj, mem_filter, mem_univ,
    true_and]

end Subtype

/-! ### The point graph is strongly regular -/

variable [Fintype V] [DecidableRel G.Adj] {s t : ℕ}

/-- **Generalized quadrangles.** The point graph of a generalized quadrangle of order `(s, t)` is
strongly regular with parameters `((s + 1)(st + 1), s(t + 1), s − 1, t + 1)`. -/
theorem isSRGWith_pointGraph (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) :
    (G.pointGraph c false).IsSRGWith ((s + 1) * (s * t + 1)) (s * (t + 1)) (s - 1) (t + 1) where
  card := by rw [Fintype.card_subtype]; exact card_points hP hc
  regular x := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      ← card_dist_eq_two hP hc x.property]
    simp only [pointGraph_adj]
    exact card_filter_subtype (c := c) (fun v ↦ G.dist x v = 2)
      (fun v hv ↦ (color_eq_of_dist_eq_two hP hv).symm.trans x.property)
  of_adj x y h := by
    rw [card_commonNeighbors_pointGraph hP,
      card_inter_of_dist_eq_two hP hc x.property (pointGraph_adj.1 h)]
  of_not_adj x y hxy h := by
    have h24 := dist_eq_two_or_four hP (c := c) (x.property.trans y.property.symm)
      (fun h' ↦ hxy (Subtype.ext h'))
    rw [card_commonNeighbors_pointGraph hP, card_inter_of_dist_eq_four hP hc y.property
      (h24.resolve_left fun h' ↦ h (pointGraph_adj.2 h'))]

/-! ### Higman's inequality -/

section Higman

variable {x y w w' : V}

/-- The points collinear with `w` and at distance at most `2` from a point `x` collinear with `w`
are the `s` points other than `w` on the line `wx`. -/
private lemma card_dist_le_two (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hw : c w = false) (hwx : G.dist w x = 2) : #{z | G.dist w z = 2 ∧ G.dist x z ≤ 2} = s := by
  classical
  obtain ⟨L, hwL, hxL⟩ := exists_adj_of_dist_eq_two hwx
  have hne : w ≠ x := by rintro rfl; simp at hwx
  have hset : ({z | G.dist w z = 2 ∧ G.dist x z ≤ 2} : Finset V) =
      (G.neighborFinset L).erase w := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hwz, hxz⟩
      refine ⟨fun h ↦ by simp [h] at hwz, ?_⟩
      rcases eq_or_ne x z with rfl | hxz'
      · exact hxL.symm
      have h24 := dist_eq_two_or_four hP (c := c)
        ((color_eq_of_dist_eq_two hP hwx).symm.trans (color_eq_of_dist_eq_two hP hwz)) hxz'
      exact (adj_of_dist_eq_two hP c hne hwL hxL (by rwa [dist_comm])
        (by rw [dist_comm]; omega)).symm
    · rintro ⟨hzw, hLz⟩
      refine ⟨dist_eq_two_of_adj c (Ne.symm hzw) hwL hLz.symm, ?_⟩
      rcases eq_or_ne x z with rfl | hxz
      · simp
      · exact (dist_eq_two_of_adj c hxz hxL hLz.symm).le
  rw [hset, card_erase_of_mem (by simp [hwL.symm]), card_neighborFinset_eq_degree,
    hc.degree_of_true (by simpa [hw] using (c.valid hwL).symm)]
  simp

omit [DecidableRel G.Adj] in
/-- If `w` is collinear with two noncollinear points `x` and `y`, no point collinear with `w` is
at distance at most `2` from both `x` and `y`. -/
private lemma disjoint_dist_le_two (hP : G.IsGeneralizedPolygon 4) (hx : c x = false)
    (hxy : G.dist x y = 4) (hxw : G.dist x w = 2) (hyw : G.dist y w = 2) :
    Disjoint ({z | G.dist w z = 2 ∧ G.dist x z ≤ 2} : Finset V)
      ({z | G.dist w z = 2 ∧ G.dist y z ≤ 2} : Finset V) := by
  have hw : c w = false := (color_eq_of_dist_eq_two hP hxw).symm.trans hx
  have hy : c y = false := (color_eq_of_dist_eq_two hP hyw).trans hw
  rw [Finset.disjoint_left]
  simp only [mem_filter, mem_univ, true_and]
  rintro z ⟨hwz, hxz⟩ ⟨-, hyz⟩
  have hz : c z = false := (color_eq_of_dist_eq_two hP hwz).symm.trans hw
  rcases eq_or_ne x z with rfl | hxz'
  · rw [dist_comm] at hxy; omega
  rcases eq_or_ne y z with rfl | hyz'
  · omega
  have hx2 := dist_eq_two_or_four hP (c := c) (hx.trans hz.symm) hxz'
  have hy2 := dist_eq_two_or_four hP (c := c) (hy.trans hz.symm) hyz'
  exact dist_ne_two hP c hxy (by rwa [dist_comm]) (by rwa [dist_comm])
    (by rw [dist_comm]; omega) (by rw [dist_comm]; omega) hwz

/-- In Cameron's count, a point `w` collinear with both of two noncollinear points `x` and `y` is
collinear with `s (t - 1)` points collinear with neither `x` nor `y`. -/
private lemma card_far_dist_eq_two (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hx : c x = false) (hxy : G.dist x y = 4) (hxw : G.dist x w = 2) (hyw : G.dist y w = 2) :
    #{z | (G.dist x z = 4 ∧ G.dist y z = 4) ∧ G.dist w z = 2} = s * (t - 1) := by
  classical
  have hw : c w = false := (color_eq_of_dist_eq_two hP hxw).symm.trans hx
  have hsplit := card_filter_add_card_filter_not (s := ({z | G.dist w z = 2} : Finset V))
    (p := fun z ↦ G.dist x z = 4 ∧ G.dist y z = 4)
  have hpar (u z : V) (hu : c u = false) (hz : G.dist w z = 2) : G.dist u z % 2 = 0 := by
    rw [← Nat.even_iff, c.even_dist_iff (hP.connected.preconnected u z), hu,
      ← color_eq_of_dist_eq_two hP hz, hw]
  have hy : c y = false := (color_eq_of_dist_eq_two hP hyw).trans hw
  have hunion : ({z | G.dist w z = 2} : Finset V).filter
      (fun z ↦ ¬(G.dist x z = 4 ∧ G.dist y z = 4)) =
      ({z | G.dist w z = 2 ∧ G.dist x z ≤ 2} : Finset V) ∪
        ({z | G.dist w z = 2 ∧ G.dist y z ≤ 2} : Finset V) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union]
    have hx4 := hP.dist_le x z
    have hy4 := hP.dist_le y z
    constructor
    · rintro ⟨hwz, h⟩
      have hx2 := hpar x z hx hwz
      have hy2 := hpar y z hy hwz
      by_contra hne
      simp only [not_or] at hne
      exact h ⟨by omega, by omega⟩
    · rintro (⟨hwz, h⟩ | ⟨hwz, h⟩) <;> exact ⟨hwz, by omega⟩
  rw [hunion, card_union_of_disjoint (disjoint_dist_le_two hP hx hxy hxw hyw),
    card_dist_le_two hP hc hw (by rwa [dist_comm]), card_dist_le_two hP hc hw (by rwa [dist_comm]),
    card_dist_eq_two hP hc hw, filter_filter] at hsplit
  have heq : #{z | (G.dist x z = 4 ∧ G.dist y z = 4) ∧ G.dist w z = 2} =
      #{z | G.dist w z = 2 ∧ G.dist x z = 4 ∧ G.dist y z = 4} := by
    simp_rw [and_comm (b := G.dist w _ = 2)]
  rw [heq]
  rcases t with _ | t
  · rw [Nat.zero_sub, mul_zero]
    rw [zero_add, mul_one] at hsplit
    omega
  · rw [Nat.add_sub_cancel]
    rw [mul_add, mul_add, mul_one] at hsplit
    omega

/-- In Cameron's count, two distinct points `w` and `w'` collinear with both of two noncollinear
points `x` and `y` are both collinear with `t - 1` points collinear with neither `x` nor `y`. -/
private lemma card_far_dist_eq_two_and_dist_eq_two (hP : G.IsGeneralizedPolygon 4)
    (hc : G.HasOrder c s t) (hx : c x = false) (hxy : G.dist x y = 4) (hxw : G.dist x w = 2)
    (hyw : G.dist y w = 2) (hxw' : G.dist x w' = 2) (hyw' : G.dist y w' = 2) (hne : w ≠ w') :
    #{z | (G.dist x z = 4 ∧ G.dist y z = 4) ∧ G.dist w z = 2 ∧ G.dist w' z = 2} = t - 1 := by
  classical
  have hw : c w = false := (color_eq_of_dist_eq_two hP hxw).symm.trans hx
  have hw' : c w' = false := (color_eq_of_dist_eq_two hP hxw').symm.trans hx
  have hy : c y = false := (color_eq_of_dist_eq_two hP hyw).trans hw
  rw [dist_comm] at hxw hyw hxw' hyw'
  have hww' : G.dist w w' = 4 := (dist_eq_two_or_four hP (c := c) (hw.trans hw'.symm)
    hne).resolve_left (dist_ne_two hP c hxy hxw hyw hxw' hyw')
  -- A point other than `u` collinear with `w` and `w'` is not collinear with `u`.
  have hfar (u z : V) (hu : c u = false) (huw : G.dist u w = 2) (huw' : G.dist u w' = 2)
      (hwz : G.dist w z = 2) (hw'z : G.dist w' z = 2) (huz : u ≠ z) : G.dist u z = 4 := by
    rw [dist_comm] at hwz hw'z
    exact (dist_eq_two_or_four hP (c := c)
      (hu.trans ((color_eq_of_dist_eq_two hP hwz).trans hw).symm) huz).resolve_left
      (dist_ne_two hP c hww' huw huw' hwz hw'z)
  have hset : ({z | G.dist w z = 2 ∧ G.dist w' z = 2} : Finset V) =
      insert x (insert y ({z | (G.dist x z = 4 ∧ G.dist y z = 4) ∧
        G.dist w z = 2 ∧ G.dist w' z = 2} : Finset V)) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hwz, hw'z⟩
      rcases eq_or_ne z x with rfl | hzx
      · exact Or.inl rfl
      rcases eq_or_ne z y with rfl | hzy
      · exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr ⟨⟨hfar x z hx (by rwa [dist_comm]) (by rwa [dist_comm]) hwz hw'z
        (Ne.symm hzx), hfar y z hy (by rwa [dist_comm]) (by rwa [dist_comm]) hwz hw'z
        (Ne.symm hzy)⟩, hwz, hw'z⟩)
    · rintro (rfl | rfl | ⟨-, h⟩)
      · exact ⟨hxw, hxw'⟩
      · exact ⟨hyw, hyw'⟩
      · exact h
  have hC := card_inter_of_dist_eq_four hP hc hw' hww'
  have hxne : x ∉ insert y ({z | (G.dist x z = 4 ∧ G.dist y z = 4) ∧
      G.dist w z = 2 ∧ G.dist w' z = 2} : Finset V) := by
    rw [mem_insert, mem_filter]
    rintro (rfl | ⟨-, ⟨h, -⟩, -⟩)
    · simp at hxy
    · simp at h
  rw [hset, card_insert_of_notMem hxne,
    card_insert_of_notMem (by simp)] at hC
  omega

omit [DecidableRel G.Adj] in
/-- A point is at distance `4` from neither of two points `x` and `y` exactly when it is one of
them or collinear with one of them. -/
private lemma filter_not_far [DecidableEq V] (hP : G.IsGeneralizedPolygon 4) (hx : c x = false)
    (hy : c y = false) :
    ({v | c v = false} : Finset V).filter (fun z ↦ ¬(G.dist x z = 4 ∧ G.dist y z = 4)) =
      ({z | z = x ∨ G.dist x z = 2} : Finset V) ∪ ({z | z = y ∨ G.dist y z = 2} : Finset V) := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨hz, h⟩
    rcases eq_or_ne z x with rfl | hxz
    · exact Or.inl (Or.inl rfl)
    rcases dist_eq_two_or_four hP (c := c) (hx.trans hz.symm) (Ne.symm hxz) with h2 | h4
    · exact Or.inl (Or.inr h2)
    rcases eq_or_ne z y with rfl | hyz
    · exact Or.inr (Or.inl rfl)
    rcases dist_eq_two_or_four hP (c := c) (hy.trans hz.symm) (Ne.symm hyz) with h2' | h4'
    · exact Or.inr (Or.inr h2')
    exact absurd ⟨h4, h4'⟩ h
  · rintro ((rfl | h) | (rfl | h))
    · exact ⟨hx, by simp⟩
    · exact ⟨(color_eq_of_dist_eq_two hP h).symm.trans hx, fun h' ↦ absurd h'.1 (by omega)⟩
    · exact ⟨hy, by simp⟩
    · exact ⟨(color_eq_of_dist_eq_two hP h).symm.trans hy, fun h' ↦ absurd h'.2 (by omega)⟩

/-- In Cameron's count, the number of points collinear with neither of two noncollinear points
`x` and `y`. -/
private lemma card_far (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hx : c x = false) (hxy : G.dist x y = 4) :
    #{z | G.dist x z = 4 ∧ G.dist y z = 4} + 2 * (s * (t + 1) + 1) =
      (s + 1) * (s * t + 1) + (t + 1) := by
  classical
  have hcol (z : V) (h : G.dist x z = 4) : c z = false := by
    have := (c.even_dist_iff (hP.connected.preconnected x z)).1 (by rw [h]; decide)
    simpa [hx] using this
  have hy := hcol y hxy
  have hsplit := card_filter_add_card_filter_not (s := ({v | c v = false} : Finset V))
    (p := fun z ↦ G.dist x z = 4 ∧ G.dist y z = 4)
  have hW : ({v | c v = false} : Finset V).filter (fun z ↦ G.dist x z = 4 ∧ G.dist y z = 4) =
      ({z | G.dist x z = 4 ∧ G.dist y z = 4} : Finset V) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨hcol z h.1, h⟩⟩
  have hA (u : V) (hu : c u = false) :
      #({z | z = u ∨ G.dist u z = 2} : Finset V) = s * (t + 1) + 1 := by
    rw [show ({z | z = u ∨ G.dist u z = 2} : Finset V) =
      insert u ({z | G.dist u z = 2} : Finset V) by ext; simp,
      card_insert_of_notMem (by simp), card_dist_eq_two hP hc hu]
  have hinter : ({z | z = x ∨ G.dist x z = 2} : Finset V) ∩
      ({z | z = y ∨ G.dist y z = 2} : Finset V) =
        ({z | G.dist x z = 2 ∧ G.dist y z = 2} : Finset V) := by
    ext z
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨rfl | hx2, rfl | hy2⟩
      · simp at hxy
      · rw [dist_comm] at hy2; omega
      · omega
      · exact ⟨hx2, hy2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, Or.inr h2⟩
  have hcu := card_union_add_card_inter ({z | z = x ∨ G.dist x z = 2} : Finset V)
    ({z | z = y ∨ G.dist y z = 2} : Finset V)
  rw [hinter, hA x hx, hA y hy, card_inter_of_dist_eq_four hP hc hy hxy] at hcu
  rw [hW, filter_not_far hP hx hy, card_points hP hc] at hsplit
  omega

/-- A generalized quadrangle has two noncollinear points. -/
private lemma exists_dist_eq_four (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) :
    ∃ x, c x = false ∧ ∃ y, c y = false ∧ G.dist x y = 4 := by
  classical
  obtain ⟨hs, ht⟩ := one_le_order hP hc
  obtain ⟨L, hL⟩ := exists_line hP c
  obtain ⟨x, hLx⟩ := (G.degree_pos_iff_exists_adj L).1 (by rw [hc.degree_of_true hL]; omega)
  have hx : c x = false := by simpa [hL] using c.valid hLx
  refine ⟨x, hx, ?_⟩
  by_contra h
  have hsub : ({v | c v = false} : Finset V) ⊆ insert x ({v | G.dist x v = 2} : Finset V) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hv ⊢
    rcases eq_or_ne v x with rfl | hvx
    · exact Or.inl rfl
    exact Or.inr ((dist_eq_two_or_four hP (c := c) (hx.trans hv.symm)
      (Ne.symm hvx)).resolve_right fun h4 ↦ h ⟨v, hv, h4⟩)
  have hle := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_points hP hc, card_dist_eq_two hP hc hx] at hle
  have hpos : 0 < s * t * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  nlinarith

/-- The first moment in Cameron's count: summed over the points `z` collinear with neither of two
noncollinear points `x` and `y`, the number of points collinear with `x`, `y` and `z`. -/
private lemma sum_card_far (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hx : c x = false) (hy : c y = false) (hxy : G.dist x y = 4) :
    ∑ z ∈ ({z | G.dist x z = 4 ∧ G.dist y z = 4} : Finset V),
      #{w ∈ ({w | G.dist x w = 2 ∧ G.dist y w = 2} : Finset V) | G.dist w z = 2} =
      (t + 1) * (s * (t - 1)) := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := ({z | G.dist x z = 4 ∧ G.dist y z = 4} : Finset V))
    (t := ({w | G.dist x w = 2 ∧ G.dist y w = 2} : Finset V)) (r := fun z w ↦ G.dist w z = 2)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, ← card_inter_of_dist_eq_four hP hc hy hxy, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun w hw ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hw
  rw [filter_filter]
  exact card_far_dist_eq_two hP hc hx hxy hw.1 hw.2

/-- The second moment in Cameron's count. -/
private lemma sum_sq_card_far (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t)
    (hx : c x = false) (hy : c y = false) (hxy : G.dist x y = 4) :
    ∑ z ∈ ({z | G.dist x z = 4 ∧ G.dist y z = 4} : Finset V),
      #{w ∈ ({w | G.dist x w = 2 ∧ G.dist y w = 2} : Finset V) | G.dist w z = 2} ^ 2 =
      (t + 1) * (s * (t - 1) + t * (t - 1)) := by
  classical
  set T : Finset V := {w | G.dist x w = 2 ∧ G.dist y w = 2} with hT
  set W : Finset V := {z | G.dist x z = 4 ∧ G.dist y z = 4} with hW
  have hTcard : #T = t + 1 := card_inter_of_dist_eq_four hP hc hy hxy
  have hTmem {w : V} (hw : w ∈ T) : G.dist x w = 2 ∧ G.dist y w = 2 := by simpa [hT] using hw
  -- Expand the square as a sum over pairs `(w, w')` of points of `T`.
  have hswap : ∑ z ∈ W, #{w ∈ T | G.dist w z = 2} ^ 2 =
      ∑ w ∈ T, ∑ w' ∈ T, #{z ∈ W | G.dist w z = 2 ∧ G.dist w' z = 2} := by
    simp_rw [card_filter, sq, sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have hinner (w : V) (hw : w ∈ T) :
      ∑ w' ∈ T, #{z ∈ W | G.dist w z = 2 ∧ G.dist w' z = 2} = s * (t - 1) + t * (t - 1) := by
    have hdiag : #{z ∈ W | G.dist w z = 2 ∧ G.dist w z = 2} = s * (t - 1) := by
      simp_rw [and_self]
      rw [hW, filter_filter]
      exact card_far_dist_eq_two hP hc hx hxy (hTmem hw).1 (hTmem hw).2
    have hoff (w' : V) (hw' : w' ∈ T.erase w) :
        #{z ∈ W | G.dist w z = 2 ∧ G.dist w' z = 2} = t - 1 := by
      rw [hW, filter_filter]
      exact card_far_dist_eq_two_and_dist_eq_two hP hc hx hxy (hTmem hw).1 (hTmem hw).2
        (hTmem (mem_of_mem_erase hw')).1 (hTmem (mem_of_mem_erase hw')).2
        (ne_of_mem_erase hw').symm
    rw [← add_sum_erase _ _ hw, hdiag, sum_congr rfl hoff, sum_const, smul_eq_mul,
      card_erase_of_mem hw, hTcard, Nat.add_sub_cancel]
  rw [hswap, sum_congr rfl hinner, sum_const, smul_eq_mul, hTcard]

/-- The point graph of a generalized quadrangle is not complete. -/
private lemma pointGraph_ne_top (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) :
    G.pointGraph c false ≠ ⊤ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_four hP hc
  exact ne_top_iff_exists_not_adj.2
    ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h' ↦ by rw [Subtype.mk.injEq] at h'; subst h'; simp at hxy,
      by rw [pointGraph_adj]; simp [hxy]⟩

end Higman

/-- The discriminant and the restricted eigenvalues of the strongly regular parameters
`((s + 1)(st + 1), s(t + 1), s − 1, t + 1)`: `√Δ = s + t`, `r = s - 1` and `s' = -t - 1`. -/
private lemma srgEigenvalues_quadrangle (hs : 1 ≤ s) :
    √(srgDiscriminant (s * (t + 1)) (s - 1) (t + 1)) = s + t ∧
      srgEigenvalueR (s * (t + 1)) (s - 1) (t + 1) = s - 1 ∧
      srgEigenvalueS (s * (t + 1)) (s - 1) (t + 1) = -t - 1 := by
  have hs' : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  have hΔ : √(srgDiscriminant (s * (t + 1)) (s - 1) (t + 1)) = s + t := by
    rw [srgDiscriminant_def, hs', show ((s : ℝ) - 1 - ((t + 1 : ℕ) : ℝ)) ^ 2 +
      4 * (((s * (t + 1) : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ)) = ((s : ℝ) + t) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  refine ⟨hΔ, ?_, ?_⟩
  · rw [srgEigenvalueR_def, hΔ, hs']
    push_cast
    ring
  · rw [srgEigenvalueS_def, hΔ, hs']
    push_cast
    ring

/-- The multiplicities of the eigenvalues of the point graph of a generalized quadrangle of
order `(s, t)`: `s (t + 1)` is simple, and the multiplicities of `s - 1` and `-t - 1` times
`s + t` are `st(s + 1)(t + 1)` and `s²(st + 1)`. -/
private lemma adjEigenMultiplicity_pointGraph (hP : G.IsGeneralizedPolygon 4)
    (hc : G.HasOrder c s t) :
    (G.pointGraph c false).adjEigenMultiplicity ((s : ℝ) * (t + 1)) = 1 ∧
      (G.pointGraph c false).adjEigenMultiplicity ((s : ℝ) - 1) * (s + t) =
        s * t * (s + 1) * (t + 1) ∧
      (G.pointGraph c false).adjEigenMultiplicity (-(t : ℝ) - 1) * (s + t) =
        s ^ 2 * (s * t + 1) := by
  have hs := (one_le_order hP hc).1
  obtain ⟨hΔ, hr, hS⟩ := srgEigenvalues_quadrangle (t := t) hs
  obtain ⟨hk1, hf, hg⟩ := (isSRGWith_pointGraph hP hc).adjEigenMultiplicity_spec (by omega)
    (pointGraph_ne_top hP hc)
  have hs' : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  rw [hΔ, hr, hs'] at hf
  rw [hΔ, hS, hs'] at hg
  push_cast at hf hg hk1
  refine ⟨hk1, ?_, ?_⟩
  · have : ((G.pointGraph c false).adjEigenMultiplicity ((s : ℝ) - 1) : ℝ) * (s + t) =
        s * t * (s + 1) * (t + 1) := by linear_combination hf / 2
    exact_mod_cast this
  · have : ((G.pointGraph c false).adjEigenMultiplicity (-(t : ℝ) - 1) : ℝ) * (s + t) =
        s ^ 2 * (s * t + 1) := by linear_combination hg / 2
    exact_mod_cast this

/-- **The spectrum of a generalized quadrangle.** For order `(s, t)` (where necessarily
`s, t ≥ 1`): `s + t` divides `st(s + 1)(t + 1)` and `s²(st + 1)`, and the point graph has spectrum
`s(t + 1)` once, `s − 1` with multiplicity `st(s + 1)(t + 1)/(s + t)` and `−t − 1` with
multiplicity `s²(st + 1)/(s + t)`. -/
theorem adjSpectrum_pointGraph [DecidableEq V] (hP : G.IsGeneralizedPolygon 4)
    (hc : G.HasOrder c s t) :
    (s + t) ∣ s * t * (s + 1) * (t + 1) ∧ (s + t) ∣ s ^ 2 * (s * t + 1) ∧
      (G.pointGraph c false).adjSpectrum = ((s : ℝ) * (t + 1)) ::ₘ
        (Multiset.replicate (s * t * (s + 1) * (t + 1) / (s + t)) ((s : ℝ) - 1) +
          Multiset.replicate (s ^ 2 * (s * t + 1) / (s + t)) (-(t : ℝ) - 1)) := by
  obtain ⟨hs, ht⟩ := one_le_order hP hc
  obtain ⟨hk1, hfN, hgN⟩ := adjEigenMultiplicity_pointGraph hP hc
  have hpos : 0 < s + t := by omega
  refine ⟨Dvd.intro_left _ hfN, Dvd.intro_left _ hgN, ?_⟩
  rw [← hfN, ← hgN, Nat.mul_div_cancel _ hpos, Nat.mul_div_cancel _ hpos]
  -- Compare the multiplicities of each real number, using that the spectrum is
  -- `{s (t + 1), s - 1, -t - 1}`.
  have h := isSRGWith_pointGraph hP hc
  have htop := pointGraph_ne_top hP hc
  have hbot := h.ne_bot (by omega) htop
  obtain ⟨-, hr, hS⟩ := srgEigenvalues_quadrangle (t := t) hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h12 : (s : ℝ) * (t + 1) ≠ s - 1 := by nlinarith [hs1, ht1]
  have h13 : (s : ℝ) * (t + 1) ≠ -t - 1 := by nlinarith [hs1, ht1]
  ext a
  rw [← adjEigenMultiplicity_eq_count_adjSpectrum, Multiset.count_cons, Multiset.count_add,
    Multiset.count_replicate, Multiset.count_replicate]
  by_cases ha1 : a = (s : ℝ) * (t + 1)
  · subst ha1
    simp [hk1, h12.symm, h13.symm]
  by_cases ha2 : a = (s : ℝ) - 1
  · subst ha2
    simp [ha1, show ¬(t = 0 ∧ s = 0) by omega]
  by_cases ha3 : a = -(t : ℝ) - 1
  · subst ha3
    simp [ha1, show ¬(s = 0 ∧ t = 0) by omega]
  have hnot : ¬0 < (G.pointGraph c false).adjEigenMultiplicity a := by
    rw [adjEigenMultiplicity_pos_iff, h.spectrum_adjMatrix htop hbot, hr, hS]
    push_cast
    simp [ha1, ha2, ha3]
  simp [ha1, Ne.symm ha2, Ne.symm ha3]
  omega

/-- The arithmetic of Cameron's count: the Cauchy–Schwarz inequality between its two moments
reads `t (t + 1) (t - 1) (s - 1) (s² - t) ≥ 0`. -/
private lemma le_sq_of_sq_le {d : ℕ} (hs : 1 < s) (ht : 2 ≤ t)
    (hd : d + 2 * (s * (t + 1) + 1) = (s + 1) * (s * t + 1) + (t + 1))
    (cs : ((t + 1) * (s * (t - 1))) ^ 2 ≤ d * ((t + 1) * (s * (t - 1) + t * (t - 1)))) :
    t ≤ s ^ 2 := by
  have hd' : (d : ℤ) = (s + 1) * (s * t + 1) + (t + 1) - 2 * (s * (t + 1) + 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hd
    push_cast at this
    linarith
  have cs' : ((t + 1 : ℤ) * (s * (t - 1))) ^ 2 ≤
      (d : ℤ) * ((t + 1) * (s * (t - 1) + t * (t - 1))) := by
    have := (Nat.cast_le (α := ℤ)).2 cs
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at this
    exact this
  rw [hd'] at cs'
  have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
  have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hX : 0 < ((t : ℤ) + 1) * ((t : ℤ) - 1) * (t : ℤ) * ((s : ℤ) - 1) :=
    mul_pos (mul_pos (mul_pos (by linarith [ht']) (by linarith [ht'])) (by linarith [ht']))
      (by linarith [hs'])
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : (s : ℤ) ^ 2 < t := by exact_mod_cast hlt
  nlinarith [mul_lt_mul_of_pos_left hlt' hX]

/-- **Higman's inequality**, first half. A generalized quadrangle of order `(s, t)` with `s > 1`
has `t ≤ s²`. -/
theorem le_sq (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) (hs : 1 < s) :
    t ≤ s ^ 2 := by
  obtain ht | ht := Nat.lt_or_ge t 2
  · nlinarith
  -- Cameron's argument: fix two noncollinear points `x` and `y`, the set `T` of the `t + 1`
  -- points collinear with both, and the set `W` of the points collinear with neither, and apply
  -- the Cauchy–Schwarz inequality to the number of points of `T` collinear with a point of `W`.
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_four hP hc
  have cs := sq_sum_le_card_mul_sum_sq
    (s := ({z | G.dist x z = 4 ∧ G.dist y z = 4} : Finset V))
    (f := fun z ↦ #{w ∈ ({w | G.dist x w = 2 ∧ G.dist y w = 2} : Finset V) | G.dist w z = 2})
  rw [sum_card_far hP hc hx hy hxy, sum_sq_card_far hP hc hx hy hxy] at cs
  exact le_sq_of_sq_le hs ht (card_far hP hc hx hxy) cs

/-- **Higman's inequality.** A generalized quadrangle of order `(s, t)` with `s, t > 1` has
`t ≤ s²` and `s ≤ t²`. -/
theorem higman (hP : G.IsGeneralizedPolygon 4) (hc : G.HasOrder c s t) (hs : 1 < s)
    (ht : 1 < t) : t ≤ s ^ 2 ∧ s ≤ t ^ 2 := by
  -- The second inequality is the first one for the dual quadrangle, with the colours exchanged.
  let c' : G.Coloring Bool := Coloring.mk (fun v ↦ !c v) fun h ↦ by simpa using c.valid h
  have hc'v (v : V) : c' v = !c v := rfl
  have hc' : G.HasOrder c' t s := hasOrder_iff.2 fun v ↦ by
    cases hv : c v <;> simp [hc'v, hasOrder_iff.1 hc v, hv]
  exact ⟨hP.le_sq hc hs, hP.le_sq hc' ht⟩

end SimpleGraph.IsGeneralizedPolygon
