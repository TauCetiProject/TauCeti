/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
public import TauCeti.Combinatorics.SimpleGraph.MooreBound

/-!
# Moore graphs are distance-regular

A finite graph `G` whose degrees are at most `k` has at most `TauCeti.mooreBound k G.diam`
vertices when it is connected (`SimpleGraph.Connected.card_le_mooreBound`). This file shows that a
graph attaining the bound is distance-regular, and computes its intersection numbers: for vertices
`x`, `y` at distance `i`, the vertex `y` has exactly one neighbour at distance `i - 1` from `x` when
`i ≥ 1`, and `k` (for `i = 0`), `k - 1` (for `1 ≤ i < G.diam`) or `0` (for `i = G.diam`)
neighbours at distance `i + 1` from `x`. So the intersection array is
`{k, k - 1, …, k - 1; 1, 1, …, 1}`.

Connectedness is not assumed: a graph with `mooreBound k G.diam` vertices is connected, because
Mathlib gives a disconnected graph the diameter `0` and `mooreBound k 0 = 1`.

## Main results

* `SimpleGraph.connected_of_card_eq_mooreBound`: a finite graph with `mooreBound k G.diam` vertices
  is connected.
* `SimpleGraph.card_adj_dist_add_one_eq_of_card_eq_mooreBound`,
  `SimpleGraph.card_adj_dist_eq_add_one_of_card_eq_mooreBound`: the numbers of neighbours of `y`
  one step closer to `x` and one step farther from `x`, as functions of the distance of `x` and
  `y`.
* `SimpleGraph.isDistanceRegular_of_card_eq_mooreBound`: such a graph is distance-regular, with
  `b_0 = k` when the diameter is at least `1`, `b_i = k - 1` for `1 ≤ i < G.diam` and `c_i = 1` for
  `1 ≤ i ≤ G.diam`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd edition, Cambridge University Press, 1993,
  Proposition 23.1 (1), p. 180.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 5.8.2, p. 91.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.9,
  p. 182.
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- A finite graph with `mooreBound k G.diam` vertices is connected: a disconnected graph has
diameter `0`, and `mooreBound k 0 = 1`. -/
theorem connected_of_card_eq_mooreBound (hcard : Fintype.card V = mooreBound k G.diam) :
    G.Connected := by
  obtain hD | hD := eq_or_ne G.diam 0
  · rw [hD, mooreBound_zero] at hcard
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hcard.le
    have : Nonempty V := Fintype.card_pos_iff.1 (hcard ▸ Nat.one_pos)
    exact ⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩
  · exact connected_of_diam_ne_zero hD

variable [DecidableRel G.Adj]

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. Then a vertex `y ≠ x` has exactly one neighbour one step closer to `x`, and `x` has
none. -/
theorem card_adj_dist_add_one_eq_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y} = if G.dist x y = 0 then 0 else 1 := by
  have hconn := connected_of_card_eq_mooreBound hcard
  have := hconn.nonempty
  split_ifs with h
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ by omega)
  · have hle := dist_le_diam (connected_iff_ediam_ne_top.1 hconn) (u := x) (v := y)
    exact (card_adj_eq_of_card_eq_mooreBound hdeg hcard x (i := G.dist x y - 1) (by omega)).2 y
      (by omega)

/-- Let `G` be a graph whose degrees are at most `k` and which has `mooreBound k G.diam`
vertices. Then the number of neighbours of `y` one step farther from `x` than `y` is `0` if `y` is
at distance `G.diam` from `x`, and otherwise `k` if `y = x` and `k - 1` if `y ≠ x`. -/
theorem card_adj_dist_eq_add_one_of_card_eq_mooreBound (hdeg : ∀ v, G.degree v ≤ k)
    (hcard : Fintype.card V = mooreBound k G.diam) (x y : V) :
    #{z | G.Adj y z ∧ G.dist x z = G.dist x y + 1} =
      if G.diam ≤ G.dist x y then 0 else if G.dist x y = 0 then k else k - 1 := by
  have hconn := connected_of_card_eq_mooreBound hcard
  have := hconn.nonempty
  split_ifs with h h0
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ ?_)
    have := dist_le_diam (connected_iff_ediam_ne_top.1 hconn) (u := x) (v := z)
    omega
  · obtain rfl := (hconn.preconnected x y).dist_eq_zero_iff.1 h0
    rw [dist_self, zero_add, card_adj_dist_eq_one_eq_degree]
    exact ((card_eq_mooreBound_iff hdeg (by omega)).1 hcard).1 x
  · exact (card_adj_eq_of_card_eq_mooreBound hdeg hcard x (i := G.dist x y) (by omega)).1
      (by omega) y rfl

/-- **Moore graphs are distance-regular.** A finite graph whose degrees are at most `k` and which
has `mooreBound k G.diam` vertices is distance-regular, with `b_0 = k` when the diameter is at
least `1`, `b_i = k - 1` for `1 ≤ i < G.diam` and `c_i = 1` for `1 ≤ i ≤ G.diam`. For diameter `0`
the graph has one vertex and `b_0 = 0`. -/
theorem isDistanceRegular_of_card_eq_mooreBound (hk : ∀ v, G.degree v ≤ k)
    (h : Fintype.card V = mooreBound k G.diam) :
    IsDistanceRegular G ∧ (1 ≤ G.diam → G.intersectionB 0 = k) ∧
      (∀ i, 1 ≤ i → i < G.diam → G.intersectionB i = k - 1) ∧
      ∀ i, 1 ≤ i → i ≤ G.diam → G.intersectionC i = 1 := by
  have hconn := connected_of_card_eq_mooreBound h
  have := hconn.nonempty
  have hG : G.IsDistanceRegular := (isDistanceRegular_def G).2 ⟨hconn, fun x y x' y' hd ↦ by
    rw [card_adj_dist_add_one_eq_of_card_eq_mooreBound hk h x y,
      card_adj_dist_add_one_eq_of_card_eq_mooreBound hk h x' y',
      card_adj_dist_eq_add_one_of_card_eq_mooreBound hk h x y,
      card_adj_dist_eq_add_one_of_card_eq_mooreBound hk h x' y', hd]
    exact ⟨rfl, rfl⟩⟩
  have hB {i : ℕ} (hi : i ≤ G.diam) :
      G.intersectionB i = if G.diam ≤ i then 0 else if i = 0 then k else k - 1 := by
    obtain ⟨x, y, rfl⟩ := exists_dist_eq_of_le_diam hi
    rw [← hG.card_adj_dist_eq_add_one_eq_intersectionB,
      card_adj_dist_eq_add_one_of_card_eq_mooreBound hk h]
  have hC {i : ℕ} (hi : i ≤ G.diam) : G.intersectionC i = if i = 0 then 0 else 1 := by
    obtain ⟨x, y, rfl⟩ := exists_dist_eq_of_le_diam hi
    rw [← hG.card_adj_dist_eq_sub_one_eq_intersectionC,
      ← card_adj_dist_add_one_eq_card_sub_one (hconn.preconnected x y),
      card_adj_dist_add_one_eq_of_card_eq_mooreBound hk h]
  refine ⟨hG, fun h1 ↦ ?_, fun i h1 hi ↦ ?_, fun i h1 hi ↦ ?_⟩
  · rw [hB (Nat.zero_le _)]
    split_ifs <;> omega
  · rw [hB hi.le]
    split_ifs <;> omega
  · rw [hC hi]
    split_ifs <;> omega

end SimpleGraph
