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
Shifting by `π/2` gives the same value `∫_0^π |cos θ| dθ = 2` for the rectified cosine, and
periodicity gives `∫_0^π |cos (kθ)| dθ = 2` for every natural `k ≠ 0`. Folding `[0, π]` at
`π/2` computes the cosine moments `∫_0^π cos(kθ) |cos θ| dθ`, the Chebyshev coefficients of `|x|`
up to the factor `c_k/π`.

Since `|sin|` is `1`-Lipschitz, it varies by at most `2π/n` on each cell of the uniform
subdivision of a period into `n` cells, so the general left-endpoint error bound
`TauCeti.intervalIntegral.norm_riemannSum_sub_integral_le` shows that the Riemann sum of `|sin|`
at the `n` equally spaced points `φ + 2πj/n`, `j < n`, exceeds this integral by at most
`(2π)² / n`. This is the form in which the integral bounds sums `∑ j, |sin (φ + 2πj/n)|` uniformly
in the phase `φ`.

## Main declarations

* `TauCeti.integral_abs_sin_add_pi`: `∫_a^{a + π} |sin θ| dθ = 2`;
* `TauCeti.integral_abs_sin_add_two_pi`: `∫_a^{a + 2π} |sin θ| dθ = 4`;
* `TauCeti.integral_abs_cos`, `TauCeti.integral_abs_cos_natCast_mul`: `∫_0^π |cos θ| dθ = 2` and
  `∫_0^π |cos (kθ)| dθ = 2` for `k ≠ 0`;
* `TauCeti.integral_cos_two_mul_mul_abs_cos`, `TauCeti.integral_cos_two_mul_add_one_mul_abs_cos`:
  `∫_0^π cos(2iθ) |cos θ| dθ = 2 (-1)^(i+1)/(4i² - 1)`, and the odd cosine moments vanish;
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

/-- `∫₀^π |cos θ| dθ = 2`, the shift of `TauCeti.integral_abs_sin_add_pi` by `π/2`. -/
theorem integral_abs_cos : ∫ θ in (0 : ℝ)..π, |cos θ| = 2 := by
  have h : ∫ θ in (0 : ℝ)..π, |cos θ| = ∫ θ in (0 : ℝ)..π, |sin (θ + π / 2)| := by
    simp [sin_add_pi_div_two]
  rw [h, intervalIntegral.integral_comp_add_right (fun θ ↦ |sin θ|), zero_add,
    add_comm π (π / 2), integral_abs_sin_add_pi]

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

/-! ### Cosine moments of `|cos|` -/

/-- Folding `[0, π]` at `π/2` with `θ ↦ π - θ`:
`∫₀^π cos(jθ) |cos θ| dθ = (1 + (-1)^j) ∫₀^{π/2} cos(jθ) cos θ dθ`. -/
private theorem integral_cos_mul_abs_cos_eq (j : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos (j * θ) * |cos θ| =
      (1 + (-1) ^ j) * ∫ θ in (0 : ℝ)..π / 2, cos (j * θ) * cos θ := by
  have hc : Continuous fun θ : ℝ ↦ cos (j * θ) * |cos θ| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hhalf : EqOn (fun θ : ℝ ↦ cos (j * θ) * |cos θ|) (fun θ ↦ cos (j * θ) * cos θ)
      (uIcc 0 (π / 2)) := fun θ hθ ↦ by
    rw [uIcc_of_le (by positivity)] at hθ
    dsimp only
    rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)]
  have hsub : ∫ θ in π / 2..π, cos (j * θ) * |cos θ| =
      ∫ θ in (0 : ℝ)..π / 2, cos (j * (π - θ)) * |cos (π - θ)| := by
    rw [intervalIntegral.integral_comp_sub_left (fun θ ↦ cos (j * θ) * |cos θ|) π]
    norm_num [sub_half]
  have hrefl (θ : ℝ) :
      cos (j * (π - θ)) * |cos (π - θ)| = (-1) ^ j * (cos (j * θ) * |cos θ|) := by
    rw [mul_sub, cos_nat_mul_pi_sub, cos_pi_sub, abs_neg, mul_assoc]
  simp_rw [hsub, hrefl, intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hhalf]
  ring

/-- `∫₀^{π/2} cos(2iθ) cos θ dθ = (-1)^(i+1)/(4i² - 1)`, by the product formula for cosines. -/
private theorem integral_cos_two_mul_mul_cos_half (i : ℕ) :
    ∫ θ in (0 : ℝ)..π / 2, cos (2 * i * θ) * cos θ = (-1) ^ (i + 1) / (4 * i ^ 2 - 1) := by
  have hm : (2 * i - 1 : ℝ) ≠ 0 := by
    intro h
    have : ((2 * i : ℕ) : ℝ) = 1 := by push_cast; linarith
    exact absurd (Nat.cast_eq_one.mp this) (by omega)
  have hp : (2 * i + 1 : ℝ) ≠ 0 := by positivity
  have hsum (θ : ℝ) : cos (2 * i * θ) * cos θ =
      (cos ((2 * i - 1) * θ) + cos ((2 * i + 1) * θ)) / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm, ← mul_assoc, two_mul_cos_mul_cos]
    congr 2 <;> ring
  simp_rw [hsum]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_comp_mul_left (fun θ ↦ cos θ) hm,
    intervalIntegral.integral_comp_mul_left (fun θ ↦ cos θ) hp, integral_cos, integral_cos]
  have h₁ : sin ((2 * i - 1) * (π / 2)) = -(-1) ^ i := by
    rw [← cos_nat_mul_pi, ← sin_sub_pi_div_two]
    ring_nf
  have h₂ : sin ((2 * i + 1) * (π / 2)) = (-1) ^ i := by
    rw [← cos_nat_mul_pi, ← sin_add_pi_div_two]
    ring_nf
  rw [h₁, h₂, show (4 * i ^ 2 - 1 : ℝ) = (2 * i - 1) * (2 * i + 1) by ring, mul_zero, mul_zero,
    sin_zero, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The even cosine moments of `|cos|` on `[0, π]`:
`∫₀^π cos(2iθ) |cos θ| dθ = 2 (-1)^(i+1)/(4i² - 1)`. At `i = 0` this is `integral_abs_cos`. -/
theorem integral_cos_two_mul_mul_abs_cos (i : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos (2 * i * θ) * |cos θ| = 2 * (-1) ^ (i + 1) / (4 * i ^ 2 - 1) := by
  have h := integral_cos_mul_abs_cos_eq (2 * i)
  push_cast at h
  rw [h, integral_cos_two_mul_mul_cos_half, pow_mul]
  norm_num
  ring

/-- The odd cosine moments of `|cos|` on `[0, π]` vanish:
`∫₀^π cos((2i + 1)θ) |cos θ| dθ = 0`. -/
theorem integral_cos_two_mul_add_one_mul_abs_cos (i : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((2 * i + 1) * θ) * |cos θ| = 0 := by
  have h := integral_cos_mul_abs_cos_eq (2 * i + 1)
  push_cast at h
  rw [h, pow_succ, pow_mul]
  norm_num

end TauCeti
