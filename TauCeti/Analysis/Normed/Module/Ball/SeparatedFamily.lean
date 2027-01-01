/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-!
# Separated sequences of balls in a real seminormed space

Given a sequence of radii, points on a line can be chosen with enough separation to give
pairwise disjoint open balls of those radii.
-/

public section

open Metric
open scoped BigOperators

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- In a seminormed real space with nontrivial topology there is a sequence of points at pairwise
distances at least `R i + R j`, for every sequence of radii `R`. In particular the balls
`ball (x i) (R i)` are pairwise disjoint. -/
theorem exists_pairwise_add_le_dist [NontrivialTopology E] (R : ℕ → ℝ) :
    ∃ x : ℕ → E, Pairwise fun i j ↦ R i + R j ≤ dist (x i) (x j) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  -- Put consecutive tangent balls of radii `|R i|` along a line.
  let t (n : ℕ) : ℝ := 2 * ∑ i ∈ Finset.range (n + 1), |R i| - |R n|
  have ht {i j : ℕ} (hij : i < j) : R i + R j ≤ t j - t i := by
    have : ∑ k ∈ Finset.range (i + 1), |R k| ≤ ∑ k ∈ Finset.range j, |R k| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hij)
        fun k _ _ ↦ abs_nonneg _
    simp only [t, Finset.sum_range_succ _ j]
    linarith [le_abs_self (R i), le_abs_self (R j)]
  have hdist (i j : ℕ) : dist (t i • v) (t j • v) = |t j - t i| := by
    rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
  refine ⟨fun n ↦ t n • v, fun i j hij ↦ ?_⟩
  beta_reduce
  rw [hdist]
  rcases hij.lt_or_gt with hij | hij
  · exact (ht hij).trans (le_abs_self _)
  · rw [abs_sub_comm, add_comm]
    exact (ht hij).trans (le_abs_self _)

end TauCeti
