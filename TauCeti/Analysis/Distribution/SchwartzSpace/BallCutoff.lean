/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Schwartz cutoffs of balls

For every ball of a finite-dimensional real normed space there is a compactly supported Schwartz
function that is `1` on the ball and at most `1` in norm. It is one of the cutoffs
`ContDiffBump.cutoffAt`.

## Main results

* `SchwartzMap.exists_hasCompactSupport_norm_le_one_eq_one_on_ball`: the existence of the cutoff.
-/

public section

open Metric
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every ball of a finite-dimensional space there is a compactly supported Schwartz function
that is equal to `1` on the ball and at most `1` in norm everywhere. -/
theorem SchwartzMap.exists_hasCompactSupport_norm_le_one_eq_one_on_ball
    [FiniteDimensional ℝ E] (x : E) (R : ℝ) :
    ∃ η : 𝓢(E, ℂ), HasCompactSupport η ∧ (∀ y, ‖η y‖ ≤ 1) ∧ ∀ y ∈ ball x R, η y = 1 := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : φ.rIn = 1 := rfl
  have hs : 0 < max R 1 := lt_max_of_lt_right one_pos
  refine ⟨φ.cutoffAt x hs.ne', φ.hasCompactSupport_cutoffAt x _, φ.norm_cutoffAt_le_one x _,
    fun y hy ↦ φ.cutoffAt_eq_one_of_mem_closedBall hs ?_⟩
  rw [hφ, mul_one]
  exact ball_subset_closedBall (ball_subset_ball (le_max_left R 1) hy)
