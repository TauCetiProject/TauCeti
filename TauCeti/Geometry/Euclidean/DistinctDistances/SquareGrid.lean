/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.DistinctDistances
import TauCeti.NumberTheory.LandauRamanujan

/-!
# Distinct distances in a square grid

The grid `{0, …, n - 1}²` in the Euclidean plane has `N = n²` points and only
`O(N / √(log N))` distinct distances (Erdős). The square of a distance between two distinct points
of the grid is a positive integer of size at most `2 n²` that is a sum of two squares, and Landau's
bound limits the number of these.

Hence a lower bound of the form `c N / log N` for the number of distinct distances of every set of
`N` points of the plane, which is the theorem of Guth and Katz, cannot be improved by more than a
factor of order `√(log N)`.

## Main definitions

* `TauCeti.squareGrid n`: the points of the plane with coordinates in `{0, …, n - 1}`.

## Main results

* `TauCeti.exists_card_distinctDistances_squareGrid_le`: the grid has at most `C n² / √(log n²)`
  distinct distances.

## References

* P. Erdős, *On sets of distances of `n` points*, Amer. Math. Monthly 53 (1946), 248–250.
* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  arXiv:1011.4105, introduction.
-/

public section

open Finset

namespace TauCeti

/-- The square grid `{0, …, n - 1}²` in the Euclidean plane. -/
noncomputable def squareGrid (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (range n ×ˢ range n).image fun x ↦ !₂[(x.1 : ℝ), (x.2 : ℝ)]

/-- The points of the grid are the pairs of natural numbers less than `n`. -/
@[simp]
theorem mem_squareGrid {n : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ squareGrid n ↔ ∃ a < n, ∃ b < n, !₂[(a : ℝ), (b : ℝ)] = v := by
  simp [squareGrid, and_assoc]

/-- The grid `{0, …, n - 1}²` has `n²` points. -/
@[simp]
theorem card_squareGrid (n : ℕ) : #(squareGrid n) = n ^ 2 := by
  rw [squareGrid, card_image_of_injective, card_product, card_range, sq]
  intro x y h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact Prod.ext (by simpa using h0) (by simpa using h1)

/-- A distance of the grid is the square root of a positive integer `k ≤ 2 n²` that is a sum of two
squares. -/
private theorem exists_eq_sqrt_of_mem_distinctDistances_squareGrid {n : ℕ} {d : ℝ}
    (hd : d ∈ (squareGrid n).distinctDistances) :
    ∃ k ∈ Ioc 0 (2 * n ^ 2), (∃ a b : ℕ, k = a ^ 2 + b ^ 2) ∧ √(k : ℝ) = d := by
  have hd0 := Finset.pos_of_mem_distinctDistances hd
  obtain ⟨p, hp, q, hq, -, rfl⟩ := Finset.mem_distinctDistances.1 hd
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_squareGrid.1 hp
  obtain ⟨a', ha', b', hb', rfl⟩ := mem_squareGrid.1 hq
  set u := ((a : ℤ) - a').natAbs
  set v := ((b : ℤ) - b').natAbs
  have hdist : √((u ^ 2 + v ^ 2 : ℕ) : ℝ) =
      dist !₂[(a : ℝ), (b : ℝ)] !₂[(a' : ℝ), (b' : ℝ)] := by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, u, v, Nat.cast_natAbs]
  have hu : u ≤ n := by lia
  have hv : v ≤ n := by lia
  refine ⟨u ^ 2 + v ^ 2, mem_Ioc.2 ⟨?_, ?_⟩, ⟨u, v, rfl⟩, hdist⟩
  · rw [← hdist, Real.sqrt_pos] at hd0
    exact_mod_cast hd0
  · have := Nat.pow_le_pow_left hu 2
    have := Nat.pow_le_pow_left hv 2
    lia

/-- **Erdős's upper bound for the distinct distances of a square grid.** There is `C > 0` such that
for every `n ≥ 2` the grid `{0, …, n - 1}²`, which has `n²` points, has at most
`C n² / √(log n²)` distinct distances. -/
theorem exists_card_distinctDistances_squareGrid_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (#(squareGrid n).distinctDistances : ℝ) ≤
        C * (n : ℝ) ^ 2 / √(Real.log ((n : ℝ) ^ 2)) := by
  classical
  obtain ⟨C, hC₀, hC⟩ := exists_card_filter_sq_add_sq_le
  refine ⟨2 * C, by positivity, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
  have hsub : (squareGrid n).distinctDistances ⊆
      image (fun k : ℕ ↦ √(k : ℝ)) {k ∈ Ioc 0 (2 * n ^ 2) | ∃ a b : ℕ, k = a ^ 2 + b ^ 2} := by
    intro d hd
    obtain ⟨k, hk, hab, hkd⟩ := exists_eq_sqrt_of_mem_distinctDistances_squareGrid hd
    exact mem_image.2 ⟨k, mem_filter.2 ⟨hk, hab⟩, hkd⟩
  have hfloor : ⌊2 * (n : ℝ) ^ 2⌋₊ = 2 * n ^ 2 := by exact_mod_cast Nat.floor_natCast (2 * n ^ 2)
  have hbound := hC (2 * (n : ℝ) ^ 2) (by linarith)
  rw [hfloor] at hbound
  calc (#(squareGrid n).distinctDistances : ℝ)
      ≤ #{k ∈ Ioc 0 (2 * n ^ 2) | ∃ a b : ℕ, k = a ^ 2 + b ^ 2} := by
        exact_mod_cast (card_le_card hsub).trans card_image_le
    _ ≤ C * (2 * (n : ℝ) ^ 2) / √(Real.log (2 * (n : ℝ) ^ 2)) := hbound
    _ ≤ C * (2 * (n : ℝ) ^ 2) / √(Real.log ((n : ℝ) ^ 2)) := by
        have : 0 < Real.log ((n : ℝ) ^ 2) := Real.log_pos hsq
        gcongr
        linarith
    _ = _ := by ring

end TauCeti
