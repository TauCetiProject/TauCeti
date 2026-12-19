/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradients of square roots and logarithms

For a real function `f` on a real Hilbert space, the chain rules `∇√f = (2√f)⁻¹ ∇f` and
`∇ log f = f⁻¹ ∇f` hold with the conventions `√a = 0` for `a ≤ 0`, `log 0 = 0` and `0⁻¹ = 0` also
where `f` is not positive: where `√f` vanishes it has a minimum, and where a continuous `f`
vanishes, `log f` has derivative `0` (`TauCeti.fderiv_log_comp_eq_zero_of_continuousAt`). The
second rule needs only continuity of `f` at the point.

## Main results

* `TauCeti.gradient_sqrt`: the gradient of `√f`, for every `f`.
* `TauCeti.gradient_log`: the gradient of `log f` at a point of continuity of `f`.
-/

public section

open Filter
open scoped Gradient Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of `√f` is `(2 √f)⁻¹ ∇f`, for every real function `f`: both sides are `0` where
`f` is not positive and where `f` is positive but not differentiable. -/
theorem gradient_sqrt (f : E → ℝ) (x : E) :
    ∇ (fun y ↦ √(f y)) x = (2 * √(f x))⁻¹ • ∇ f x := by
  rcases le_or_gt (f x) 0 with hx | hx
  · have hmin : IsLocalMin (fun y ↦ √(f y)) x :=
      .of_forall fun y ↦ (Real.sqrt_eq_zero_of_nonpos hx).trans_le (Real.sqrt_nonneg _)
    simp [gradient, hmin.fderiv_eq_zero, Real.sqrt_eq_zero_of_nonpos hx]
  by_cases hf : DifferentiableAt ℝ f x
  · simpa only [one_div, Function.comp_def] using ((Real.hasDerivAt_sqrt hx.ne').comp_hasGradientAt
      (g := f) hf.hasGradientAt).gradient
  · -- `f` is the square of `√f` near `x`, so `√f` is not differentiable either
    have hs : ¬ DifferentiableAt ℝ (fun y ↦ √(f y)) x := fun hd ↦ hf <| by
      refine (hd.pow 2).congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (Real.sqrt_pos.2 hx))] with y hy
      simp [Real.sq_sqrt (Real.sqrt_pos.1 hy).le]
    rw [gradient_eq_zero_of_not_differentiableAt hs, gradient_eq_zero_of_not_differentiableAt hf,
      smul_zero]

/-- The gradient of `log f` at a point of continuity of `f` is `f⁻¹ ∇f`. Where `f` vanishes, both
sides are `0`; where `f` is nonzero but not differentiable, `log f` is not differentiable either,
since `f = ± exp (log f)` near the point. -/
theorem gradient_log {f : E → ℝ} {x : E} (hf : ContinuousAt f x) :
    ∇ (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • ∇ f x := by
  rcases eq_or_ne (f x) 0 with hx | hx
  · simp [gradient, fderiv_log_comp_eq_zero_of_continuousAt hf hx, hx]
  by_cases hd : DifferentiableAt ℝ f x
  · exact ((Real.hasDerivAt_log hx).comp_hasGradientAt (g := f) hd.hasGradientAt).gradient
  have hl : ¬ DifferentiableAt ℝ (fun y ↦ Real.log (f y)) x := fun hl ↦ hd <| by
    rcases hx.lt_or_gt with hneg | hpos
    · refine hl.exp.neg.congr_of_eventuallyEq ?_
      filter_upwards [hf.eventually (gt_mem_nhds hneg)] with y hy
      rw [Pi.neg_apply, Real.exp_log_eq_abs hy.ne, abs_of_neg hy, neg_neg]
    · refine hl.exp.congr_of_eventuallyEq ?_
      filter_upwards [hf.eventually (lt_mem_nhds hpos)] with y hy
      rw [Real.exp_log hy]
  rw [gradient_eq_zero_of_not_differentiableAt hl, gradient_eq_zero_of_not_differentiableAt hd,
    smul_zero]

end TauCeti
