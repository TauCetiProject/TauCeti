/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Exponential weights times real powers

For continuous real-valued functions, a real exponential weight times a nonnegative
power of an absolute value is continuous.

For `x > 0`, the weight `x ^ (a - 1) * exp (-x)` of the Gamma integral has the inverse
`x ^ (1 - a) * exp x`, which normalizes the upper incomplete Gamma function.
-/

public section

/-- The product of a continuous exponential weight and a nonnegative power of an absolute value
is continuous. -/
theorem Continuous.exp_mul_abs_rpow {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {p : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : 0 ≤ p) :
    Continuous (fun x ↦ Real.exp (f x) * |g x| ^ p) :=
  (Real.continuous_exp.comp hf).mul (hg.abs.rpow_const fun _ ↦ Or.inr hp)

/-- The factors `x ^ (1 - a) * exp x` and `x ^ (a - 1) * exp (-x)` cancel for `x > 0`. -/
theorem Real.rpow_mul_exp_mul_rpow_mul_exp_neg (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (x ^ (a - 1) * Real.exp (-x)) = 1 := by
  rw [mul_mul_mul_comm, ← Real.rpow_add hx, ← Real.exp_add]
  simp
