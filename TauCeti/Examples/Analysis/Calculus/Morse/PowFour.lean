/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The negative gradient flow of `x⁴` on `ℝ`

The function `f(x) = x⁴` on `ℝ` has a degenerate critical point at `0`. This file records the two
scalar computations shared by its test cases: the gradient `∇f(x) = 4 x³`
(`TauCeti.gradient_pow_four`), and the explicit solution `t ↦ x₀ (1 + 8 x₀² t)^(-1/2)` of the
negative gradient equation `x' = -4 x³` (`TauCeti.hasDerivAt_mul_rpow_neg_gradient_pow_four`).

They are used for the polynomial rate of convergence to a degenerate critical point
(`TauCeti.Geometry.Manifold.Morse.Examples.ExponentialConvergence`) and for the sharpness of the
Łojasiewicz exponent and length bound (`TauCeti.Examples.Analysis.Calculus.Morse.Lojasiewicz`).
-/

public section

namespace TauCeti

/-- The gradient of `x ↦ x⁴` on `ℝ` is `x ↦ 4 x³`. -/
theorem gradient_pow_four (x : ℝ) : gradient (fun y : ℝ ↦ y ^ 4) x = 4 * x ^ 3 := by
  rw [gradient_eq_deriv']
  simp

/-- The curve `t ↦ x₀ (1 + 8 x₀² t)^(-1/2)` solves the negative gradient equation `x' = -4 x³` of
`x⁴` where `1 + 8 x₀² t > 0`. -/
theorem hasDerivAt_mul_rpow_neg_gradient_pow_four {x₀ t : ℝ} (ht : 0 < 1 + 8 * x₀ ^ 2 * t) :
    HasDerivAt (fun s ↦ x₀ * (1 + 8 * x₀ ^ 2 * s) ^ (-(1 / 2 : ℝ)))
      (-gradient (fun y : ℝ ↦ y ^ 4) (x₀ * (1 + 8 * x₀ ^ 2 * t) ^ (-(1 / 2 : ℝ)))) t := by
  have h1 : HasDerivAt (fun s ↦ 1 + 8 * x₀ ^ 2 * s) (8 * x₀ ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (8 * x₀ ^ 2)).const_add 1
  have key : ((1 + 8 * x₀ ^ 2 * t) ^ (-(1 / 2 : ℝ))) ^ 3 =
      (1 + 8 * x₀ ^ 2 * t) ^ (-(1 / 2 : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  convert (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).const_mul x₀ using 1
  rw [gradient_pow_four, mul_pow, key]
  ring

end TauCeti
