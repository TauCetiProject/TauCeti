/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Combinations of the cosine and the sine

A point `(a cos θ, a sin θ)` in polar coordinates has squared radius `a²`
(`Real.mul_cos_sq_add_mul_sin_sq`).

The solutions `F(t) = a cos t + b sin t` of the harmonic oscillator `u'' = -u` come with their
derivatives `G(t) = b cos t - a sin t`. Their cross difference at two times depends only on the
time difference: `F(u) G(v) - G(u) F(v) = (a² + b²) sin (u - v)`
(`Real.mul_sub_mul_eq_mul_sin_sub`). This is the trigonometric form of the Christoffel–Darboux
numerator, which produces the sine kernel in bulk scaling limits.

The sum of `(a cos iα + b sin iα)²` over `0 ≤ i < n`, multiplied by `2 sin α`, telescopes
(`Real.two_mul_sin_mul_sum_range_sq`). When `sin (nα) = 0` and `sin α ≠ 0` the sum is
`n (a² + b²) / 2` (`Real.sum_range_sq_mul_cos_add_mul_sin`).

Shifting the phase of the cosine by `Φ` multiplies the cross difference of a sine and a cosine
by `cos Φ`: `sin A cos (B - Φ) - cos (A - Φ) sin B = cos Φ sin (A - B)` for complex `A`, `B`, `Φ`
(`Complex.sin_mul_cos_sub_sub_cos_sub_mul_sin`). This evaluates the determinant of pairs of
functions of the form `sin θ` and `cos (θ - Φ)`, such as the Wronskian of trigonometric
approximations of Hermite–Biehler functions. For the pairs `(c sin A / u, c cos (A - Φ) / v)` and
`(d sin B / u, d cos (B - Φ) / v)` the determinant is `c d cos Φ sin (A - B) / (u v)`
(`Complex.mul_sin_div_mul_cos_sub_div_sub`), and with the second pair conjugated and `u`, `v`, `Φ`
real it is `c conj d cos Φ sin (A - conj B) / (u v)`
(`Complex.mul_sin_div_mul_conj_cos_sub_div_sub`).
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

/-- The sum of the squares of `a cos iα + b sin iα` over `0 ≤ i < n`, multiplied by `2 sin α`. -/
theorem two_mul_sin_mul_sum_range_sq (a b α : ℝ) (n : ℕ) :
    2 * sin α * ∑ i ∈ Finset.range n, (a * cos (i * α) + b * sin (i * α)) ^ 2 =
      n * sin α * (a ^ 2 + b ^ 2) + sin (n * α) *
        ((a ^ 2 - b ^ 2) * cos (n * α - α) + 2 * (a * b) * sin (n * α - α)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [add_one_mul (n : ℝ) α, add_sub_cancel_right, sin_add, cos_sub, sin_sub]
    linear_combination sin α * (a ^ 2 + b ^ 2) * sin_sq_add_cos_sq (n * α)

/-- If `sin (nα) = 0` and `sin α ≠ 0`, then the squares of `a cos iα + b sin iα` over `0 ≤ i < n`
have the sum `n (a² + b²) / 2`. -/
theorem sum_range_sq_mul_cos_add_mul_sin {α : ℝ} (hα : sin α ≠ 0) (a b : ℝ) {n : ℕ}
    (hn : sin (n * α) = 0) :
    ∑ i ∈ Finset.range n, (a * cos (i * α) + b * sin (i * α)) ^ 2 =
      n * (a ^ 2 + b ^ 2) / 2 := by
  have h := two_mul_sin_mul_sum_range_sq a b α n
  rw [hn, zero_mul, add_zero] at h
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) ?_
  linear_combination h

end Real

namespace Complex

open scoped ComplexConjugate

/-- The cross difference of a sine and a phase-shifted cosine at two points:
`sin A cos (B - Φ) - cos (A - Φ) sin B = cos Φ sin (A - B)`. -/
theorem sin_mul_cos_sub_sub_cos_sub_mul_sin (A B Φ : ℂ) :
    sin A * cos (B - Φ) - cos (A - Φ) * sin B = cos Φ * sin (A - B) := by
  rw [cos_sub, cos_sub, sin_sub]
  ring

/-- The determinant of the pairs `(c sin A / u, c cos (A - Φ) / v)` and
`(d sin B / u, d cos (B - Φ) / v)` is `c d cos Φ sin (A - B) / (u v)`. -/
theorem mul_sin_div_mul_cos_sub_div_sub (c d u v A B Φ : ℂ) :
    c * sin A / u * (d * cos (B - Φ) / v) - c * cos (A - Φ) / v * (d * sin B / u) =
      c * d * cos Φ * sin (A - B) / (u * v) := by
  linear_combination (c * d / (u * v)) * sin_mul_cos_sub_sub_cos_sub_mul_sin A B Φ

/-- For real `u`, `v`, `Φ`, the determinant of the pair `(c sin A / u, c cos (A - Φ) / v)` and the
conjugate of the pair `(d sin B / u, d cos (B - Φ) / v)` is
`c conj d cos Φ sin (A - conj B) / (u v)`. -/
theorem mul_sin_div_mul_conj_cos_sub_div_sub (c d A B : ℂ) (u v Φ : ℝ) :
    c * sin A / u * conj (d * cos (B - Φ) / v) - c * cos (A - Φ) / v * conj (d * sin B / u) =
      c * conj d * cos Φ * sin (A - conj B) / (u * v) := by
  simp only [map_div₀, map_mul, conj_ofReal, ← sin_conj, ← cos_conj, map_sub]
  exact mul_sin_div_mul_cos_sub_div_sub c (conj d) u v A (conj B) Φ

end Complex
