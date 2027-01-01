/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral of `|sin|` over a period

The rectified sine `|sin|` is `π`-periodic and equals `sin` on `[0, π]`, so its integral over any
interval of length `π` is `∫_0^π sin = 2`, and over any interval of length `2π` it is `4`.
Shifting by `π/2` gives the same value `∫_0^π |cos θ| dθ = 2` for the rectified cosine, and
periodicity gives `∫_0^π |cos (kθ)| dθ = 2` for every natural `k ≠ 0`. A combination
`a cos θ + b sin θ` is a shifted cosine of amplitude `√(a² + b²)`, so
`∫_0^π |a cos θ + b sin θ| dθ = 2 √(a² + b²)`. Reflecting `[π/2, π]` onto
`[0, π/2]` and integrating `cos(kθ) cos θ` in closed form gives the cosine moments of `|cos|`:
`∫_0^π cos(kθ) |cos θ| dθ` vanishes for odd `k` and equals `(-1)^(j+1) 2/(4j² - 1)` for `k = 2j`.

Since `|sin|` is `1`-Lipschitz, it varies by at most `2π/n` on each cell of the uniform
subdivision of a period into `n` cells, so the general left-endpoint error bound
`LipschitzWith.norm_riemannSum_sub_integral_le` shows that the Riemann sum of `|sin|`
at the `n` equally spaced points `φ + 2πj/n`, `j < n`, exceeds this integral by at most
`(2π)² / n`. This is the form in which the integral bounds sums `∑ j, |sin (φ + 2πj/n)|` uniformly
in the phase `φ`. The same argument over a half period bounds the sums `∑ j, |sin (φ + πj/n)|`
from below by `(2 - π² / n) n / π`.

## Main declarations

* `TauCeti.integral_abs_sin_add_pi`: `∫_a^{a + π} |sin θ| dθ = 2`;
* `TauCeti.integral_abs_sin_add_two_pi`: `∫_a^{a + 2π} |sin θ| dθ = 4`;
* `TauCeti.integral_abs_cos`, `TauCeti.integral_abs_cos_natCast_mul`: `∫_0^π |cos θ| dθ = 2` and
  `∫_0^π |cos (kθ)| dθ = 2` for `k ≠ 0`;
* `TauCeti.integral_abs_mul_cos_add_mul_sin`, `TauCeti.lintegral_eNorm_mul_cos_add_mul_sin`:
  `∫_0^π |a cos θ + b sin θ| dθ = 2 √(a² + b²)`, as an interval integral and as a lower integral;
* `TauCeti.integral_cos_mul_abs_cos_of_odd`, `TauCeti.integral_cos_two_mul_mul_abs_cos`: the
  cosine moments `∫_0^π cos(kθ) |cos θ| dθ` for odd and even `k`;
* `TauCeti.abs_riemannSum_abs_sin_sub_integral_le`: the absolute error of the left Riemann sum
  of `|sin|` over any interval of signed length `L` is at most `L² / n`, for `n ≠ 0`;
* `TauCeti.mul_sum_abs_sin_add_le`: the equally spaced Riemann sum of `|sin|` over a period is at
  most `4 + (2π)² / n`;
* `TauCeti.two_sub_pi_sq_div_le_mul_sum_abs_sin_add`: the equally spaced Riemann sum of `|sin|`
  over a half period is at least `2 - π² / n`.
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

/-- `∫₀^π |cos θ| dθ = 2`, the shift of `TauCeti.integral_abs_sin_add_pi` by `π/2`. -/
theorem integral_abs_cos : ∫ θ in (0 : ℝ)..π, |cos θ| = 2 := by
  have h : ∫ θ in (0 : ℝ)..π, |cos θ| = ∫ θ in (0 : ℝ)..π, |sin (θ + π / 2)| := by
    simp [sin_add_pi_div_two]
  rw [h, intervalIntegral.integral_comp_add_right (fun θ ↦ |sin θ|), zero_add,
    add_comm π (π / 2), integral_abs_sin_add_pi]

/-- `∫₀^π |a cos θ + b sin θ| dθ = 2 √(a² + b²)`: the integrand is `√(a² + b²)` times a shift
of `|sin|`. -/
theorem integral_abs_mul_cos_add_mul_sin (a b : ℝ) :
    ∫ θ in (0 : ℝ)..π, |a * cos θ + b * sin θ| = 2 * √(a ^ 2 + b ^ 2) := by
  have h (θ : ℝ) : |a * cos θ + b * sin θ| =
      √(a ^ 2 + b ^ 2) * |sin (θ + (π / 2 - (a + b * Complex.I : ℂ).arg))| := by
    rw [mul_cos_add_mul_sin_eq_norm_mul_cos_sub_arg, abs_mul, abs_norm, Complex.norm_add_mul_I,
      ← sin_add_pi_div_two, sub_add_eq_add_sub, add_sub_assoc]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun θ ↦ |sin θ|), zero_add, add_comm π,
    integral_abs_sin_add_pi, mul_comm]

/-- `∫₀^π |a cos θ + b sin θ| dθ = 2 √(a² + b²)` as a lower integral over `(0, π]`: the
extended nonnegative form of `TauCeti.integral_abs_mul_cos_add_mul_sin`. -/
theorem lintegral_eNorm_mul_cos_add_mul_sin (a b : ℝ) :
    ∫⁻ θ in Ioc 0 π, ‖a * cos θ + b * sin θ‖ₑ = ENNReal.ofReal (2 * √(a ^ 2 + b ^ 2)) := by
  have hint : MeasureTheory.IntegrableOn (fun θ ↦ a * cos θ + b * sin θ) (Ioc 0 π) :=
    ((by fun_prop : Continuous fun θ ↦ a * cos θ + b * sin θ)
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint,
    ← intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [norm_eq_abs, integral_abs_mul_cos_add_mul_sin]

/-- `∫₀^π |cos(kθ)| dθ = 2` for every natural number `k ≠ 0`, by periodicity of `|cos|`. -/
theorem integral_abs_cos_natCast_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..π, |cos (k * θ)| = 2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hper : Function.Periodic (fun θ ↦ |cos θ|) π := fun θ ↦ by simp [cos_add_pi]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ |cos θ|) hk', mul_zero]
  have := hper.intervalIntegral_add_zsmul_eq (k : ℤ) 0 fun _ _ ↦
    (by fun_prop : Continuous fun θ ↦ |cos θ|).intervalIntegrable _ _
  simp only [zero_add, natCast_zsmul, nsmul_eq_mul] at this
  rw [this, integral_abs_cos, smul_eq_mul]
  field_simp

/-- The integral `∫₀^{π/2} cos(kθ) cos θ dθ = -cos(kπ/2)/(k² - 1)`, for `k² ≠ 1`. -/
private theorem integral_cos_mul_cos_zero_pi_div_two {k : ℝ} (hk : k ^ 2 ≠ 1) :
    ∫ θ in (0 : ℝ)..π / 2, cos (k * θ) * cos θ = -cos (k * (π / 2)) / (k ^ 2 - 1) := by
  rw [integral_cos_mul_mul_cos hk]
  simp [neg_div]

/-- Reflection `θ ↦ π - θ`: the integral of `cos(kθ) |cos θ|` over `[π/2, π]` is `(-1)^k` times
the integral of `cos(kθ) cos θ` over `[0, π/2]`. -/
private theorem integral_cos_mul_abs_cos_pi_div_two_pi (k : ℕ) :
    ∫ θ in π / 2..π, cos (k * θ) * |cos θ| =
      (-1) ^ k * ∫ θ in (0 : ℝ)..π / 2, cos (k * θ) * cos θ := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ cos (k * θ) * |cos θ|) (a := 0) (b := π / 2) π
  simp only [sub_zero, show π - π / 2 = π / 2 by ring] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hθ
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  rw [mul_sub, cos_nat_mul_pi_sub, cos_pi_sub, abs_neg, abs_of_nonneg hcos, mul_assoc]

/-- The integral `∫₀^π cos(kθ) |cos θ| dθ` is `(1 + (-1)^k) ∫₀^{π/2} cos(kθ) cos θ dθ`. -/
private theorem integral_cos_mul_abs_cos (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos (k * θ) * |cos θ| =
      (1 + (-1) ^ k) * ∫ θ in (0 : ℝ)..π / 2, cos (k * θ) * cos θ := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ cos (k * θ) * |cos θ|) MeasureTheory.volume
      a b := fun a b ↦ by apply Continuous.intervalIntegrable; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) π),
    integral_cos_mul_abs_cos_pi_div_two_pi, add_mul, one_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hθ
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)]

/-- **The odd cosine moments of `|cos|` vanish.** For odd `k`, `∫₀^π cos(kθ) |cos θ| dθ = 0`:
the reflection `θ ↦ π - θ` changes the sign of the integrand. -/
theorem integral_cos_mul_abs_cos_of_odd {k : ℕ} (hk : Odd k) :
    ∫ θ in (0 : ℝ)..π, cos (k * θ) * |cos θ| = 0 := by
  rw [integral_cos_mul_abs_cos, hk.neg_one_pow, add_neg_cancel, zero_mul]

/-- **The even cosine moments of `|cos|`.** For every natural `j`,
`∫₀^π cos(2jθ) |cos θ| dθ = (-1)^(j+1) 2/(4j² - 1)`. -/
theorem integral_cos_two_mul_mul_abs_cos (j : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((2 * j : ℕ) * θ) * |cos θ| =
      (-1) ^ (j + 1) * 2 / (4 * j ^ 2 - 1) := by
  have hj : ((2 * j : ℕ) : ℝ) ^ 2 ≠ 1 := by
    have h : (2 * j) ^ 2 ≠ 1 := fun h ↦ by rw [Nat.pow_eq_one] at h; omega
    exact_mod_cast h
  rw [integral_cos_mul_abs_cos, (even_two_mul j).neg_one_pow,
    integral_cos_mul_cos_zero_pi_div_two hj,
    show ((2 * j : ℕ) : ℝ) * (π / 2) = j * π by push_cast; ring, cos_nat_mul_pi]
  push_cast
  ring

/-- For `n ≠ 0` and any real `L`, the left Riemann sum of `|sin|` at the points
`φ + j (L / n)` differs from its integral over `φ..φ + L` by at most `L² / n`. -/
theorem abs_riemannSum_abs_sin_sub_integral_le {n : ℕ} (hn : n ≠ 0) (φ L : ℝ) :
    |L / n * (∑ j ∈ Finset.range n, |sin (φ + j * (L / n))|) -
      (∫ t in φ..φ + L, |sin t|)| ≤ L ^ 2 / n := by
  simpa only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    lipschitzWith_sin.norm.norm_riemannSum_sub_integral_le φ (φ + L) hn

/-- **Riemann sums of `|sin|` over a period.** For every phase `φ`, the Riemann sum of `|sin|` at
the `n` equally spaced points `φ + j (2π / n)`, `j < n`, is at most the integral `4` plus
`(2π)² / n`. -/
theorem mul_sum_abs_sin_add_le (n : ℕ) (φ : ℝ) :
    2 * π / n * ∑ j ∈ Finset.range n, |sin (φ + j * (2 * π / n))| ≤ 4 + (2 * π) ^ 2 / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := abs_riemannSum_abs_sin_sub_integral_le hn φ (2 * π)
  rw [integral_abs_sin_add_two_pi] at h
  linarith [(abs_sub_le_iff.1 h).1]

/-- **Riemann sums of `|sin|` over a half period.** For every phase `φ` and `n ≠ 0`, the Riemann
sum of `|sin|` at the `n` equally spaced points `φ + j (π / n)`, `j < n`, is at least the integral
`2` minus `π² / n`. -/
theorem two_sub_pi_sq_div_le_mul_sum_abs_sin_add {n : ℕ} (hn : n ≠ 0) (φ : ℝ) :
    2 - π ^ 2 / n ≤ π / n * ∑ j ∈ Finset.range n, |sin (φ + j * (π / n))| := by
  have h := abs_riemannSum_abs_sin_sub_integral_le hn φ π
  rw [integral_abs_sin_add_pi] at h
  linarith [(abs_sub_le_iff.1 h).2]

end TauCeti
