/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import TauCeti.Analysis.Optimization.PolyakLojasiewicz.Basic

/-!
# The Polyak–Łojasiewicz modulus of a smooth function

The modulus of a nonconstant `K`-smooth function satisfying the Polyak–Łojasiewicz condition
never exceeds `K`. At every point `x` the condition and smoothness sandwich the squared gradient
norm, `2 * μ * (f x - ⨅ y, f y) ≤ ‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - ⨅ y, f y)`, for any real `μ`;
a nonconstant function has a point where the objective gap is positive, so `μ ≤ K`.

## Main statements

* `TauCeti.PolyakLojasiewicz.le_of_lipschitzSmoothWith`: `μ ≤ K` for a nonconstant
  `K`-smooth function.

## References

* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and
  proximal-gradient methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016.
-/

public section

open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ : ℝ} {f : E → ℝ}

/-- **The modulus is at most the smoothness constant.** If a `K`-smooth function satisfying the
Polyak–Łojasiewicz condition with modulus `μ` is not constant, then `μ ≤ K`. -/
theorem PolyakLojasiewicz.le_of_lipschitzSmoothWith (hpl : PolyakLojasiewicz μ f)
    (hf : LipschitzSmoothWith ℝ K f) {x y : E} (hxy : f y < f x) : μ ≤ K := by
  have hgap : 0 < f x - ⨅ z, f z := sub_pos.2 ((ciInf_le hpl.bddBelow y).trans_lt hxy)
  have h := (hpl.le x).trans (hf.norm_gradient_sq_le (fun z ↦ ciInf_le hpl.bddBelow z) x)
  nlinarith

end TauCeti
