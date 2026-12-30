/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nearest vertices of subdivided cubical grids

Measure lengths in coarse edge units. Each coarse cell is an integer box, possibly
degenerate along some axes. Rounding preserves all such boxes simultaneously, so it
restricts to any subcomplex. For odd subdivisions, including every triadic refinement,
this gives the unique nearest vertex in the Euclidean metric.
-/

public section

namespace TauCeti.CubicalGrid

open WithLp

variable {ι : Type*}

/-- Coordinatewise rounding stays in every closed integer box containing the point.
In particular a coordinate fixed on a face remains fixed. -/
theorem round_mem_Icc {x : ι → ℝ} {l u : ι → ℤ}
    (hx : x ∈ Set.Icc (fun i ↦ (l i : ℝ)) (fun i ↦ (u i : ℝ))) :
    (fun i ↦ round (x i)) ∈ Set.Icc l u := by
  have hm : Monotone (round : ℝ → ℤ) := by
    intro a b hab
    rw [round_eq, round_eq]
    exact Int.floor_mono (add_le_add_left hab _)
  exact ⟨fun i ↦ by simpa using hm (hx.1 i), fun i ↦ by simpa using hm (hx.2 i)⟩

/-- A fine vertex in an odd subdivision is strictly nearer to its coordinatewise
rounding than to any other coarse lattice point. -/
theorem dist_round_lt [Fintype ι] {n : ℕ} (hn : Odd n)
    (a b : ι → ℤ) (hb : (fun i ↦ round ((a i : ℝ) / n)) ≠ b) :
    let x : EuclideanSpace ℝ ι := toLp 2 fun i ↦ (a i : ℝ) / n
    dist x (toLp 2 fun i ↦ (round (x i) : ℝ)) < dist x (toLp 2 fun i ↦ (b i : ℝ)) := by
  intro x
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  apply Finset.sum_lt_sum
  · intro i _
    rw [Real.dist_eq, Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (round_le (x i) (b i)) _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact pow_lt_pow_left₀ (Int.abs_sub_round_div_lt (K := ℝ) (a i) (b i) hn hi)
      (abs_nonneg _) (by decide)

end TauCeti.CubicalGrid
