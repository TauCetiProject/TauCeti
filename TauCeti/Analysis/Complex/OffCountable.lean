/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Continuous functions that are differentiable off a countable set

* `Complex.analyticOnNhd_of_differentiable_off_countable`: a continuous function on an open subset
  of `ℂ` that is complex differentiable off a countable set is analytic. This is the version on an
  open set of Mathlib's `Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable`.
-/

public section

open Metric Set
open scoped NNReal

/-- A function that is continuous on an open set `U` and complex differentiable at the points of `U`
off a countable set is analytic on `U`. -/
theorem Complex.analyticOnNhd_of_differentiable_off_countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U s : Set ℂ} (hU : IsOpen U)
    (hs : s.Countable) (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ s, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  lift R to ℝ≥0 using hR.le
  exact (hasFPowerSeriesOnBall_of_differentiable_off_countable hs (hc.mono hball)
    (fun w hw ↦ hd w ⟨hball (ball_subset_closedBall hw.1), hw.2⟩) (NNReal.coe_pos.1 hR)).analyticAt
