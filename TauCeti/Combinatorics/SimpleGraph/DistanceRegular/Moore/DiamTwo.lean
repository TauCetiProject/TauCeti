/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.MooreBound
import TauCeti.Combinatorics.SimpleGraph.Diam
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Moore graphs of diameter two are strongly regular

A `k`-regular graph of diameter `2` has at most `mooreBound k 2 = k ^ 2 + 1` vertices. This file
shows that a graph attaining this bound is strongly regular with parameters `(k ^ 2 + 1, k, 0, 1)`:
two adjacent vertices have no common neighbour, and two distinct nonadjacent vertices have
exactly one. The pentagon, the Petersen graph and the Hoffman–Singleton graph are examples, with
`k = 2`, `3` and `7`.

The proof counts neighbours by distance. For vertices `x` and `y`, the neighbours of `y` split
into those one step closer to `x`, those at the same distance from `x` as `y`, and those one step
farther. In a graph attaining the Moore bound, a vertex `y ≠ x` has exactly one neighbour one step
closer to `x`; when `y` is adjacent to `x` it also has `k - 1` neighbours one step farther, so none
at distance `1` from `x`. For `y` at distance `2` from `x`, the unique neighbour one step closer
to `x` is the unique common neighbour of `x` and `y`.

## Main results

* `SimpleGraph.isSRGWith_of_diam_eq_two`: a `k`-regular graph of diameter `2` with
  `mooreBound k 2` vertices is strongly regular with parameters `(mooreBound k 2, k, 0, 1)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 9.1.5, p. 117, and §12.7, p. 178.
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- **Moore graphs of diameter two are strongly regular.** A `k`-regular graph of diameter `2`
with `mooreBound k 2 = k ^ 2 + 1` vertices is strongly regular with parameters
`(k ^ 2 + 1, k, 0, 1)`: adjacent vertices have no common neighbour, and distinct nonadjacent
vertices have exactly one. -/
theorem isSRGWith_of_diam_eq_two (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 2)
    (hcard : Fintype.card V = mooreBound k 2) :
    G.IsSRGWith (Fintype.card V) k 0 1 := by
  have hdeg (v : V) : G.degree v ≤ k := (hreg v).le
  rw [← hdiam] at hcard
  refine ⟨rfl, hreg, fun x y hxy ↦ ?_, fun x y hne hna ↦ ?_⟩
  · -- The neighbours of `y` split by their distance `0`, `1` or `2` from `x`; there are `1` and
    -- `k - 1` of them at distance `0` and `2`, out of `k`.
    have h := card_adj_dist_add_card_add_card_eq_degree (G := G) x y
    rw [card_adj_dist_add_one_eq_of_card_eq_mooreBound hdeg hcard,
      card_adj_dist_eq_add_one_of_card_eq_mooreBound hdeg hcard, dist_eq_one_iff_adj.2 hxy,
      hdiam, hreg y] at h
    rw [← card_adj_dist_eq_one_eq_card_commonNeighbors]
    simp only [one_ne_zero, ↓reduceIte, Nat.not_ofNat_le_one] at h
    omega
  · -- `y` is at distance `2` from `x`, and has exactly one neighbour at distance `1` from `x`.
    have h := card_adj_dist_add_one_eq_of_card_eq_mooreBound hdeg hcard x y
    rw [dist_eq_two_of_diam_eq_two hdiam hne hna] at h
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h
    rw [← card_adj_dist_eq_one_eq_card_commonNeighbors, ← h]
    exact congrArg card (filter_congr fun z _ ↦ and_congr_right fun _ ↦ by omega)

end SimpleGraph
