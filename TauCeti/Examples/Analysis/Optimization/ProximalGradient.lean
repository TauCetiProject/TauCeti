/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.ProximalGradient.Quadratic

/-!
# Examples of projected gradient steps

A unit projected gradient step for half the squared distance projects the center onto a unit ball.
-/

open TauCeti Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a unit ball and a center of norm two, the step lands at half the center,
independently of the initial point. -/
example (c x : E) (hc : ‖c‖ = 2) :
    proxGradientStep (fun y ↦ ‖y - c‖ ^ 2 / 2)
      (constraintIndicator (closedBall (0 : E) 1)) 1 x = (1 / 2 : ℝ) • c := by
  rw [Set.Nonempty.proxGradientStep_norm_sub_sq_div_two_constraintIndicator
    ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
    (convex_closedBall _ _), metricProj_closedBall 0 zero_le_one,
    centeredRadialRetraction_zero, radialRetraction_of_le_norm (show 1 ≤ ‖c‖ by rw [hc]; norm_num),
    hc]
