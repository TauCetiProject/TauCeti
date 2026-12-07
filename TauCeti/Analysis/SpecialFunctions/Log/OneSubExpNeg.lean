/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The function `t ↦ log (1 - exp (-t))`

On the open half-line `(0, ∞)` the function `t ↦ log (1 - exp (-t))` is strictly increasing and
tends to `-∞` as `t → 0⁺`. It is the derivative of `t ↦ Li₂(exp (-t))`, so these two facts say how
the slope of that dilogarithm decreases to `-∞` as `t → 0⁺`.

## Main results

* `Real.strictMonoOn_log_one_sub_exp_neg`: `t ↦ log (1 - exp (-t))` is strictly increasing on
  `(0, ∞)`.
* `Real.tendsto_log_one_sub_exp_neg_nhdsGT_zero`: `log (1 - exp (-t)) → -∞` as `t → 0⁺`.
-/

public section

open Filter Set Topology

namespace Real

/-- On `(0, ∞)` the function `t ↦ log (1 - exp (-t))` is strictly increasing. -/
theorem strictMonoOn_log_one_sub_exp_neg :
    StrictMonoOn (fun t ↦ log (1 - exp (-t))) (Ioi 0) := fun _ hs _ _ hst ↦
  log_lt_log (one_sub_exp_neg_pos hs) (sub_lt_sub_left (exp_lt_exp.2 (neg_lt_neg hst)) 1)

/-- As `t → 0⁺`, `log (1 - exp (-t))` tends to `-∞`. -/
theorem tendsto_log_one_sub_exp_neg_nhdsGT_zero :
    Tendsto (fun t ↦ log (1 - exp (-t))) (𝓝[>] 0) atBot := by
  refine tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · have : Continuous fun t : ℝ ↦ 1 - exp (-t) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact one_sub_exp_neg_pos ht

end Real
