/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Combinations of the cosine and the sine

The solutions `F(t) = a cos t + b sin t` of the harmonic oscillator `u'' = -u` come with their
derivatives `G(t) = b cos t - a sin t`. Their cross difference at two times depends only on the
time difference: `F(u) G(v) - G(u) F(v) = (a² + b²) sin (u - v)`
(`Real.mul_sub_mul_eq_mul_sin_sub`). This is the trigonometric form of the Christoffel–Darboux
numerator, which produces the sine kernel in bulk scaling limits. Both are bounded by `|a| + |b|`
(`Real.abs_mul_cos_add_mul_sin_le`).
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

/-- A combination `a cos t + b sin t` is bounded by `|a| + |b|`. This is the rotated form of
`TauCeti.abs_neg_sin_mul_add_cos_mul_le`. -/
theorem abs_mul_cos_add_mul_sin_le (a b t : ℝ) : |a * cos t + b * sin t| ≤ |a| + |b| :=
  calc |a * cos t + b * sin t| = |-sin t * -b + cos t * a| := by congr 1; ring
    _ ≤ |-b| + |a| := TauCeti.abs_neg_sin_mul_add_cos_mul_le t (-b) a
    _ = |a| + |b| := by rw [abs_neg, add_comm]

end Real
