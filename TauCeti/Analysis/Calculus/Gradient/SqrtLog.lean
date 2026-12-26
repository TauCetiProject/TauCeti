/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Gradients of square roots and logarithms

For a real function `f` on a real Hilbert space, the chain rules `∇√f = (2√f)⁻¹ ∇f` and
`∇ log f = f⁻¹ ∇f` hold with the conventions `√a = 0` for `a ≤ 0`, `log 0 = 0` and `0⁻¹ = 0` also
where `f` is not positive or not differentiable; the second needs only continuity of `f` at the
point. They are the gradient forms of the chain rules for the Fréchet derivative on any real
normed space, `TauCeti.fderiv_sqrt_comp` and `TauCeti.fderiv_log_comp_of_continuousAt`.

## Main results

* `TauCeti.gradient_sqrt`: the gradient of `√f`, for every `f`.
* `TauCeti.gradient_log`: the gradient of `log f` at a point of continuity of `f`.
-/

public section

open scoped Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of `√f` is `(2 √f)⁻¹ ∇f`, for every real function `f`: both sides are `0` where
`f` is not positive and where `f` is positive but not differentiable. -/
theorem gradient_sqrt (f : E → ℝ) (x : E) :
    ∇ (fun y ↦ √(f y)) x = (2 * √(f x))⁻¹ • ∇ f x := by
  simp only [gradient, fderiv_sqrt_comp, map_smul]

/-- The gradient of `log f` at a point of continuity of `f` is `f⁻¹ ∇f`. Where `f` vanishes, both
sides are `0`; where `f` is nonzero but not differentiable, `log f` is not differentiable either,
since `f = ± exp (log f)` near the point. -/
theorem gradient_log {f : E → ℝ} {x : E} (hf : ContinuousAt f x) :
    ∇ (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • ∇ f x := by
  simp only [gradient, fderiv_log_comp_of_continuousAt hf, map_smul]

end TauCeti
