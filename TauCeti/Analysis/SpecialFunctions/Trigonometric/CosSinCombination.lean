/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Combinations of the cosine and the sine

The solutions `F(t) = a cos t + b sin t` of the harmonic oscillator `u'' = -u` come with their
derivatives `G(t) = b cos t - a sin t`. Their cross difference at two times depends only on the
time difference: `F(u) G(v) - G(u) F(v) = (a² + b²) sin (u - v)`
(`Real.mul_sub_mul_eq_mul_sin_sub`). This is the trigonometric form of the Christoffel–Darboux
numerator, which produces the sine kernel in bulk scaling limits.

A point `(a cos θ, a sin θ)` in polar coordinates has squared radius `a²`
(`Real.mul_cos_sq_add_mul_sin_sq`).
-/

public section

namespace Real

/-- The cross difference of `a cos + b sin` and `b cos - a sin` at two times `u` and `v`:
`(a cos u + b sin u)(b cos v - a sin v) - (b cos u - a sin u)(a cos v + b sin v) =
(a² + b²) sin (u - v)`. -/
theorem mul_sub_mul_eq_mul_sin_sub (a b u v : ℝ) :
    (a * cos u + b * sin u) * (b * cos v - a * sin v) -
      (b * cos u - a * sin u) * (a * cos v + b * sin v) = (a ^ 2 + b ^ 2) * sin (u - v) := by
  rw [sin_sub]
  ring

/-- The squared radius in polar coordinates: `(a cos θ)² + (a sin θ)² = a²`. -/
@[simp]
theorem mul_cos_sq_add_mul_sin_sq (a θ : ℝ) : (a * cos θ) ^ 2 + (a * sin θ) ^ 2 = a ^ 2 := by
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

end Real
