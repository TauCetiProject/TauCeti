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

Shifting the phase of the cosine by `Φ` multiplies the cross difference of a sine and a cosine
by `cos Φ`: `sin A cos (B - Φ) - cos (A - Φ) sin B = cos Φ sin (A - B)` for complex `A`, `B`, `Φ`
(`Complex.sin_mul_cos_sub_sub_cos_sub_mul_sin`). This evaluates the determinant of pairs of
functions of the form `sin θ` and `cos (θ - Φ)`, such as the Wronskian of trigonometric
approximations of Hermite–Biehler functions.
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

end Real

namespace Complex

/-- The cross difference of a sine and a phase-shifted cosine at two points:
`sin A cos (B - Φ) - cos (A - Φ) sin B = cos Φ sin (A - B)`. -/
theorem sin_mul_cos_sub_sub_cos_sub_mul_sin (A B Φ : ℂ) :
    sin A * cos (B - Φ) - cos (A - Φ) * sin B = cos Φ * sin (A - B) := by
  rw [cos_sub, cos_sub, sin_sub]
  ring

end Complex
