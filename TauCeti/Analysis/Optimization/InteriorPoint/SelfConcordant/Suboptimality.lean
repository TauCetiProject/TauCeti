/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Newton.Decrement
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# Suboptimality of a self-concordant function in terms of the Newton decrement

Let `f` be self-concordant on `U`, let `x ∈ U`, and let `λ = λ(f, x)` be the Newton decrement of `f`
at `x`. If `D²f(x)` is invertible and `λ < 1`, then

`f(x) - f(y) ≤ -λ - log (1 - λ)` for every `y ∈ U`.

So `f` is bounded below on `U`, and `f(x)` exceeds its infimum there by at most `-λ - log (1 - λ)`.
It is not assumed that `f` attains its infimum, or that `f` tends to infinity at the frontier of
`U`.

For `f(x) = x - log x` on `(0, ∞)` the bound is an equality for `0 < x ≤ 1` and `y = 1`. The
function `-log` on `(0, ∞)` has `λ = 1` everywhere and is unbounded below, so `λ < 1` cannot be
weakened to `λ ≤ 1`.

## Main results

* `TauCeti.SelfConcordantOn.sub_le_of_newtonDecrement_lt_one`: the bound on `f(x) - f(y)`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, (9.49),
  p. 502.
* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item VIII, (2.16), p. 28.
-/

public section

namespace TauCeti

/-- A tangent to the logarithm with slope `μ > 0` gives an affine upper bound on the objective
gap in terms of the local norm of the displacement. -/
theorem SelfConcordantOn.sub_le_affine_localNorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x y : E} {μ : ℝ}
    (hf : SelfConcordantOn f U) (hx : x ∈ U) (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hy : y ∈ U) (hμ : 0 < μ) :
    f x - f y ≤ (newtonDecrement f x - 1 + μ) * localNorm f x (y - x) + μ - Real.log μ - 1 := by
  have hr := localNorm_nonneg f x (y - x)
  -- With `r = |y - x|ₓ`, the lower bound along the segment and `Df(x)[y - x] ≥ -λ r` give
  -- `f x - f y ≤ λ r - r + log (1 + r)`.
  have hlow := (hf.bounds (h := y - x) hx (by simpa using hy)).1
  rw [add_sub_cancel] at hlow
  have hslope := neg_le_of_abs_le <|
    abs_fderiv_apply_le_newtonDecrement_mul_localNorm hH (hf.fderiv_fderiv_self_nonneg hx) (y - x)
  linarith [Real.log_le_mul_sub_log_sub_one (by linarith : 0 < 1 + localNorm f x (y - x)) hμ]

/-- **Suboptimality in terms of the Newton decrement** (Boyd and Vandenberghe, (9.49); Nemirovski,
§2.2, item VIII). If `f` is self-concordant on `U`, `x ∈ U`, the second derivative of `f` at `x` is
invertible and the Newton decrement `λ` of `f` at `x` is less than `1`, then
`f(x) - f(y) ≤ -λ - log (1 - λ)` for every `y ∈ U`. In finite dimension a positive definite second
derivative is invertible, by `ContinuousLinearMap.isInvertible_of_pos`. -/
theorem SelfConcordantOn.sub_le_of_newtonDecrement_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x y : E} (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hlam : newtonDecrement f x < 1) (hy : y ∈ U) :
    f x - f y ≤ -newtonDecrement f x - Real.log (1 - newtonDecrement f x) := by
  linarith [hf.sub_le_affine_localNorm hx hH hy (sub_pos.2 hlam)]

end TauCeti
