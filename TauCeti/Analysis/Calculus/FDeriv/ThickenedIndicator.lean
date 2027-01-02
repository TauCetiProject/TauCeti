/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Topology.MetricSpace.ThickenedIndicator

/-!
# The derivative of a thickened indicator

On a real normed space, the `ε`-thickened indicator of a set `s` is `ε⁻¹`-Lipschitz, attains its
maximum `1` on the closure of `s` and its minimum `0` off the `ε`-thickening of `s`. Its derivative
therefore has norm at most `ε⁻¹` and vanishes off the shell between the two sets.

## Main results

* `TauCeti.enorm_fderiv_coe_thickenedIndicator_le`: the derivative of the `ε`-thickened indicator
  of `s` is bounded by `ε⁻¹` times the indicator of `thickening ε s \ closure s`.
-/

public section

open Metric Set

namespace TauCeti

/-- The derivative of the `ε`-thickened indicator of `s` has norm at most `ε⁻¹`, and it vanishes
off the shell `thickening ε s \ closure s`. At the points where the indicator is not
differentiable, `fderiv` is zero by convention, so the bound holds there as well. -/
theorem enorm_fderiv_coe_thickenedIndicator_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) (s : Set E) (x : E) :
    ‖fderiv ℝ (fun y ↦ (thickenedIndicator hε s y : ℝ)) x‖ₑ ≤
      (thickening ε s \ closure s).indicator (fun _ ↦ ENNReal.ofReal ε⁻¹) x := by
  by_cases hx : x ∈ thickening ε s \ closure s
  · rw [indicator_of_mem hx, ← ofReal_norm, ← Real.coe_toNNReal _ (inv_nonneg.2 hε.le),
      Real.toNNReal_inv]
    exact ENNReal.ofReal_le_ofReal
      (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_coe_thickenedIndicator hε s))
  rw [indicator_of_notMem hx, nonpos_iff_eq_zero]
  suffices h : fderiv ℝ (fun y ↦ (thickenedIndicator hε s y : ℝ)) x = 0 by
    rw [h, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  rw [Set.mem_sdiff, not_and_or, not_not] at hx
  rcases hx with hx | hx
  · refine IsLocalMin.fderiv_eq_zero (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [coe_thickenedIndicator_eq_zero hε s hx]
    exact NNReal.coe_nonneg _
  · refine IsLocalMax.fderiv_eq_zero (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [thickenedIndicator_one_of_mem_closure hε s hx]
    exact_mod_cast thickenedIndicator_le_one hε s y

end TauCeti
