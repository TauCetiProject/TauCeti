/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral of `|sin|` over a period

The rectified sine `|sin|` is `π`-periodic and equals `sin` on `[0, π]`, so its integral over any
interval of length `π` is `∫_0^π sin = 2`, and over any interval of length `2π` it is `4`.

Since `|sin|` is `1`-Lipschitz, it varies by at most `2π/n` on each cell of the uniform
subdivision of a period into `n` cells, so the general left-endpoint error bound
`TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le` shows that the Riemann sum of `|sin|`
at the `n` equally spaced points `φ + 2πj/n`, `j < n`, exceeds this integral by at most
`(2π)² / n`. This is the form in which the integral bounds sums `∑ j, |sin (φ + 2πj/n)|` uniformly
in the phase `φ`.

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
`(2π)² / n`. -/
theorem mul_sum_abs_sin_add_le (n : ℕ) (φ : ℝ) :
    2 * π / n * ∑ j ∈ Finset.range n, |sin (φ + j * (2 * π / n))| ≤ 4 + (2 * π) ^ 2 / n := by
  obtain _ | N := n
  · simp
  have hN : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
  -- the left endpoints of the uniform subdivision of `[φ, φ + 2π]` into `N + 1` cells
  have hpt (k : ℕ) : AffineMap.lineMap φ (φ + 2 * π) ((k : ℝ) / (N + 1 : ℝ)) =
      φ + k * (2 * π / (N + 1)) := by
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  -- on each cell `|sin|` stays within the cell length `2π / (N + 1)` of its left endpoint value
  have hosc : ∀ k < N + 1, ∀ t ∈ uIoc (AffineMap.lineMap φ (φ + 2 * π) ((k : ℝ) / (N + 1 : ℝ)))
      (AffineMap.lineMap φ (φ + 2 * π) (((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ))),
      ‖|sin (AffineMap.lineMap φ (φ + 2 * π) ((k : ℝ) / (N + 1 : ℝ)))| - |sin t|‖ ≤
        2 * π / (N + 1) := fun k _ t ht ↦ by
    rw [hpt, hpt, uIoc_of_le (by push_cast; nlinarith [pi_pos, div_pos two_pi_pos hN])] at ht
    push_cast at ht
    rw [Real.norm_eq_abs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sin_sub_sin_le _ _).trans ?_)
    rw [hpt, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have h := intervalIntegral.norm_riemannSum_sub_integral_le
    ((continuous_abs.comp continuous_sin).intervalIntegrable φ (φ + 2 * π)) N hosc
  simp only [Function.comp_apply, hpt, add_sub_cancel_left, smul_eq_mul,
    integral_abs_sin_add_two_pi, Real.norm_eq_abs, abs_of_pos two_pi_pos] at h
  push_cast
  calc 2 * π / (N + 1) * ∑ j ∈ Finset.range (N + 1), |sin (φ + j * (2 * π / (N + 1)))|
      ≤ 4 + 2 * π / (N + 1) * (2 * π) := by linarith [(abs_sub_le_iff.1 h).1]
    _ = 4 + (2 * π) ^ 2 / (N + 1) := by ring

end TauCeti
