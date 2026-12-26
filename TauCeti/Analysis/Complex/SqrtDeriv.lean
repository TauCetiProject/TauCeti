/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Complex.Sqrt

/-!
# The chain rule for the principal square root

If `f` has derivative `f'` at `x` and `f x` lies in the slit plane, then `y ↦ √(f y)` has
derivative `f' / (2 √(f x))` at `x` (`HasDerivAt.csqrt`). Mathlib's `Complex.hasDerivAt_sqrt`
writes the derivative of `√` at `z` as `z ^ (-1/2) / 2`; the form here, with `√(f x)` in the
denominator, is the one that cancels against other square roots in elementary antiderivatives.

## Main results

* `HasDerivAt.csqrt`: the chain rule for `Complex.sqrt`.
-/

public section

open Complex

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- **Chain rule for the principal square root.** If `f` has derivative `f'` at `x` and `f x`
lies in the slit plane, then `y ↦ √(f y)` has derivative `f' / (2 √(f x))` at `x`. -/
theorem HasDerivAt.csqrt {f : 𝕜 → ℂ} {f' : ℂ} {x : 𝕜} (hf : HasDerivAt f f' x)
    (hx : f x ∈ slitPlane) : HasDerivAt (fun y => sqrt (f y)) (f' / (2 * sqrt (f x))) x := by
  have h := (hasDerivAt_sqrt hx).comp x hf
  have hne : sqrt (f x) ≠ 0 := fun h0 => by simpa [h0] using (sqrt_re_pos_iff _).2 hx
  -- Both `(√f)²` (differentiated by the product rule from `h`) and `f` itself have a derivative
  -- at `x`, and they are the same function, so uniqueness of derivatives identifies the two
  -- values; solving for the derivative of `√f` gives `f' / (2 √(f x))`.
  have hsq : HasDerivAt (fun y => sqrt (f y) ^ 2) f' x := by
    simpa only [sq_sqrt] using hf
  have heq := (h.pow 2).unique hsq
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at heq
  refine h.congr_deriv ?_
  rw [eq_div_iff (mul_ne_zero two_ne_zero hne)]
  linear_combination heq
