/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness of the logarithm of a squared norm

For a `Cⁿ` function `f` with values in an inner product space, the function `log ‖f‖²` is `Cⁿ`
wherever `f` does not vanish: `‖f‖²` is `Cⁿ` (`ContDiff.norm_sq`) and positive there, and the
logarithm is smooth away from `0` (`ContDiff.log`).

## Main results

* `ContDiffAt.log_norm_sq`: `log ‖f‖²` is `Cⁿ` at a point where `f` is `Cⁿ` and nonzero.
* `ContDiff.log_norm_sq`: `log ‖f‖²` is `Cⁿ` when `f` is `Cⁿ` and nowhere zero.
-/

public section

variable (𝕜 : Type*) {E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : F → E}

include 𝕜

/-- Where a `Cⁿ` function `f` does not vanish, `log ‖f‖²` is `Cⁿ`. -/
theorem ContDiffAt.log_norm_sq {x : F} (hf : ContDiffAt ℝ n f x) (hx : f x ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ Real.log (‖f y‖ ^ 2)) x :=
  (hf.norm_sq 𝕜).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))

/-- For a nowhere-vanishing `Cⁿ` function `f`, the function `log ‖f‖²` is `Cⁿ`. -/
theorem ContDiff.log_norm_sq (hf : ContDiff ℝ n f) (h : ∀ x, f x ≠ 0) :
    ContDiff ℝ n fun x ↦ Real.log (‖f x‖ ^ 2) :=
  (hf.norm_sq 𝕜).log fun x ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (h x))
