/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The integral of `|sin|` over a period

The rectified sine `|sin|` is `π`-periodic and equals `sin` on `[0, π]`, so its integral over any
interval of length `π` is `∫_0^π sin = 2`, and over any interval of length `2π` it is `4`.

Since `|sin|` is `1`-Lipschitz, the Riemann sum of `|sin|` at the `n` equally spaced points
`φ + 2πj/n`, `j < n`, exceeds this integral by at most `(2π)² / n`. This is the form in which the
integral bounds sums `∑ j, |sin (φ + 2πj/n)|` uniformly in the phase `φ`.

## Main declarations

* `TauCeti.integral_abs_sin_add_pi`: `∫_a^{a + π} |sin θ| dθ = 2`;
* `TauCeti.integral_abs_sin_add_two_pi`: `∫_a^{a + 2π} |sin θ| dθ = 4`;
* `TauCeti.mul_sum_abs_sin_add_le`: the equally spaced Riemann sum of `|sin|` over a period is at
  most `4 + (2π)² / n`.
-/

public section

open Real Set

namespace TauCeti

/-- **The integral of `|sin|` over a period.** For every real `a`, `∫_a^{a + π} |sin θ| dθ = 2`:
`|sin|` is `π`-periodic, and on `[0, π]` it is `sin`. -/
theorem integral_abs_sin_add_pi (a : ℝ) : ∫ θ in a..a + π, |sin θ| = 2 := by
  have hper : Function.Periodic (fun θ ↦ |sin θ|) π := fun θ ↦ by simp [sin_add_pi]
  rw [hper.intervalIntegral_add_eq a 0, zero_add,
    intervalIntegral.integral_congr fun θ hθ ↦ abs_of_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (uIcc_of_le pi_pos.le ▸ hθ).1 (uIcc_of_le pi_pos.le ▸ hθ).2)]
  simp [integral_sin]
  norm_num

/-- For every real `a`, `∫_a^{a + 2π} |sin θ| dθ = 4`, two periods of `|sin|`. -/
theorem integral_abs_sin_add_two_pi (a : ℝ) : ∫ θ in a..a + 2 * π, |sin θ| = 4 := by
  have hint (b c : ℝ) : IntervalIntegrable (fun θ ↦ |sin θ|) MeasureTheory.volume b c :=
    (continuous_abs.comp continuous_sin).intervalIntegrable b c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (a + π)) (hint _ _),
    integral_abs_sin_add_pi, show a + 2 * π = a + π + π by ring, integral_abs_sin_add_pi]
  norm_num

/-- **Riemann sums of `|sin|` over a period.** For every phase `φ`, the Riemann sum of `|sin|` at
the `n` equally spaced points `φ + j (2π / n)`, `j < n`, is at most the integral `4` plus
`(2π)² / n`: on each cell of length `2π / n` the `1`-Lipschitz function `|sin|` stays within
`2π / n` of its value at the left endpoint. -/
theorem mul_sum_abs_sin_add_le (n : ℕ) (φ : ℝ) :
    2 * π / n * ∑ j ∈ Finset.range n, |sin (φ + j * (2 * π / n))| ≤ 4 + (2 * π) ^ 2 / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set h := 2 * π / n with hh
  have hpos : 0 < h := by positivity
  have hint (b c : ℝ) : IntervalIntegrable (fun θ ↦ |sin θ|) MeasureTheory.volume b c :=
    (continuous_abs.comp continuous_sin).intervalIntegrable b c
  -- on a cell of length `h`, `|sin|` is at least its left endpoint value minus `h`
  have hstep (x : ℝ) : h * |sin x| ≤ (∫ θ in x..x + h, |sin θ|) + h ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (f := fun _ ↦ |sin x| - h)
      (le_add_of_nonneg_right hpos.le)
      intervalIntegrable_const (hint x (x + h)) fun θ hθ ↦ by
        have h1 := abs_sub_abs_le_abs_sub (sin x) (sin θ)
        have h2 := abs_sin_sub_sin_le x θ
        have h3 : |x - θ| ≤ h := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hθ.1])]
          linarith [hθ.2]
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
    nlinarith
  have hsum : ∑ j ∈ Finset.range n, ∫ θ in (φ + j * h)..(φ + (j + 1 : ℕ) * h), |sin θ| = 4 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ φ + j * h)
      fun k _ ↦ hint _ _]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hh, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    exact integral_abs_sin_add_two_pi φ
  calc h * ∑ j ∈ Finset.range n, |sin (φ + j * h)|
      = ∑ j ∈ Finset.range n, h * |sin (φ + j * h)| := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range n,
          ((∫ θ in (φ + j * h)..(φ + (j + 1 : ℕ) * h), |sin θ|) + h ^ 2) := by
        gcongr with j
        convert hstep (φ + j * h) using 3
        push_cast
        ring
    _ = 4 + (2 * π) ^ 2 / n := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]
        field_simp

end TauCeti
