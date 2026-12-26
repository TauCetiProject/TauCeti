/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Support
public import TauCeti.Probability.BrownianMotion.Support

/-!
# Open sets of paths under Wiener measure and under the Brownian bridge law

Wiener measure charges every open set of paths that contains a path starting at `0`, and the
standard Brownian bridge law every open set that contains a path vanishing at both ends. The
condition on the path cannot be dropped: nonempty open sets of paths that miss these closed sets are
null.

## Main results

* `TauCeti.Examples.BrownianSupport.wienerMeasure_setOf_lt_eval_zero`: the open set
  `{ω | 1 < ω 0}` is null for Wiener measure.
* `TauCeti.Examples.BrownianSupport.standardBrownianBridgeMeasure_forall_abs_lt_pos`: the bridge
  stays in `(-ε, ε)` with positive probability.
* `TauCeti.Examples.BrownianSupport.standardBrownianBridgeMeasure_setOf_pos_eval_one`: the open set
  `{x | 0 < x 1}` is null for the bridge law.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal

namespace TauCeti.Examples.BrownianSupport

/-- The open set of paths starting above `1` is null for Wiener measure. -/
theorem wienerMeasure_setOf_lt_eval_zero : wienerMeasure {ω : C(ℝ≥0, ℝ) | 1 < ω 0} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_eval_zero_wienerMeasure] with ω hω
  simp [hω]

/-- The standard Brownian bridge stays in `(-ε, ε)` with positive probability. -/
theorem standardBrownianBridgeMeasure_forall_abs_lt_pos {ε : ℝ} (hε : 0 < ε) :
    0 < standardBrownianBridgeMeasure {x : C(I, ℝ) | ∀ t, |x t| < ε} := by
  have h : {x : C(I, ℝ) | ∀ t, |x t| < ε} = Metric.ball 0 ε := by
    ext x
    simp only [mem_ofPred_eq, Metric.mem_ball, ContinuousMap.dist_lt_iff hε, Real.dist_eq,
      zero_apply, sub_zero]
  rw [h]
  exact standardBrownianBridgeMeasure_pos_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε)
    rfl rfl

/-- The open set of paths positive at time `1` is null for the standard Brownian bridge law. -/
theorem standardBrownianBridgeMeasure_setOf_pos_eval_one :
    standardBrownianBridgeMeasure {x : C(I, ℝ) | 0 < x 1} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_eval_one_standardBrownianBridgeMeasure] with x hx
  simp [hx]

end TauCeti.Examples.BrownianSupport
