/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of real polynomials from the sign of the derivative

A real polynomial is monotone on a convex set when its formal derivative is nonnegative on the
interior of the set, and antitone when it is nonpositive there. These are the polynomial forms of
Mathlib's `monotoneOn_of_deriv_nonneg` and `antitoneOn_of_deriv_nonpos`.

## Main results

* `Polynomial.monotoneOn_eval_of_derivative_nonneg`: monotonicity from a nonnegative derivative.
* `Polynomial.antitoneOn_eval_of_derivative_nonpos`: antitonicity from a nonpositive derivative.
-/

public section

namespace Polynomial

variable {p : Polynomial ℝ} {s : Set ℝ}

/-- A real polynomial whose derivative is nonnegative on the interior of a convex set is monotone
on the set. -/
theorem monotoneOn_eval_of_derivative_nonneg (hs : Convex ℝ s)
    (h : ∀ z ∈ interior s, 0 ≤ p.derivative.eval z) : MonotoneOn (fun z ↦ p.eval z) s :=
  monotoneOn_of_deriv_nonneg hs p.differentiable.continuous.continuousOn
    (fun z _ ↦ (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz ↦
      (p.hasDerivAt z).deriv ▸ h z hz

/-- A real polynomial whose derivative is nonpositive on the interior of a convex set is antitone
on the set. -/
theorem antitoneOn_eval_of_derivative_nonpos (hs : Convex ℝ s)
    (h : ∀ z ∈ interior s, p.derivative.eval z ≤ 0) : AntitoneOn (fun z ↦ p.eval z) s :=
  antitoneOn_of_deriv_nonpos hs p.differentiable.continuous.continuousOn
    (fun z _ ↦ (p.hasDerivAt z).differentiableAt.differentiableWithinAt) fun z hz ↦
      (p.hasDerivAt z).deriv ▸ h z hz

end Polynomial
