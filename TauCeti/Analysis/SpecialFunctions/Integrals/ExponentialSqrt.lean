/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential tails with a square-root exponent

Polynomials in `v` are dominated by `exp (c √v)` for every `c > 0`. The square-root
exponential `exp (-c √v)` is integrable on the positive ray, and its tail is an exponential
times a linear factor in `√v`, hence at most `4 / c² · exp (-(c / 2) √v)`. With `v = log t`,
this evaluates the tail of the majorant `t⁻¹ exp (-c √(log t))` for the error term in the
classical prime number theorem, which is integrable on `(1, ∞)`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Real

/-- The square-root exponential `exp (-r √v)` is integrable on the positive ray. -/
theorem integrableOn_Ioi_exp_neg_mul_sqrt {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun v : ℝ ↦ exp (-r * √v)) (Ioi 0) := by
  simpa [sqrt_eq_rpow] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1 / 2)
    (by norm_num) (by norm_num) hr

end Real

namespace TauCeti

/-- A power of `1 + u` is dominated by `exp (c √u)`, uniformly in `u ≥ 0`. -/
theorem exists_one_add_pow_le_mul_exp_mul_sqrt (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K, ∀ u : ℝ, 0 ≤ u → (1 + u) ^ n ≤ K * exp (c * √u) := by
  refine ⟨(2 * n).factorial / c ^ (2 * n) * exp c, fun u hu ↦ ?_⟩
  have h₁ : 1 + u ≤ (1 + √u) ^ 2 := by nlinarith [sq_sqrt hu, sqrt_nonneg u]
  have h₂ := pow_div_factorial_le_exp (x := c * (1 + √u)) (by positivity) (2 * n)
  rw [div_le_iff₀ (by positivity)] at h₂
  calc (1 + u) ^ n ≤ ((1 + √u) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) h₁ n
    _ = (c * (1 + √u)) ^ (2 * n) / c ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, mul_div_cancel_left₀ _ (by positivity)]
    _ ≤ exp (c * (1 + √u)) * (2 * n).factorial / c ^ (2 * n) := by gcongr
    _ = _ := by rw [mul_add, mul_one, exp_add]; ring

/-- The tail of the square-root exponential at a nonnegative cutoff. -/
theorem integral_Ioi_exp_neg_mul_sqrt {c V : ℝ} (hc : 0 < c) (hV : 0 ≤ V) :
    (∫ v in Ioi V, exp (-c * √v)) = 2 / c ^ 2 * (1 + c * √V) * exp (-c * √V) := by
  have hsub := integral_comp_rpow_Ioi_of_pos' (p := 2) (g := fun v ↦ exp (-c * √v))
    two_pos hV
  norm_num [← sqrt_eq_rpow, rpow_two, sqrt_sq_eq_abs, smul_eq_mul] at hsub
  have hsub' : (∫ u in Ioi (√V), 2 * u * exp (-c * u)) = ∫ v in Ioi V, exp (-c * √v) := by
    refine Eq.trans (b := ∫ u in Ioi (√V), 2 * u * exp (-(c * |u|))) ?_ ?_
    · exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [abs_of_nonneg ((sqrt_nonneg V).trans hu.le), neg_mul]
    · simpa only [neg_mul] using hsub
  rw [← hsub']
  let F (u : ℝ) := -(2 / c ^ 2) * (1 + c * u) * exp (-c * u)
  have hd (u : ℝ) (_hu : u ∈ Ici (√V)) : HasDerivAt F (2 * u * exp (-c * u)) u := by
    convert (((hasDerivAt_id u).const_mul c).const_add 1 |>.const_mul (-(2 / c ^ 2))).mul
      (((hasDerivAt_id u).const_mul (-c)).exp) using 1
    · rfl
    · simp only [id_eq]
      field_simp
      ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h₁ : Tendsto (fun u : ℝ ↦ exp (-c * u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    have h₂ : Tendsto (fun u : ℝ ↦ u * exp (-c * u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
    simpa only [mul_add, add_mul, one_mul, mul_assoc, mul_zero, add_zero, F] using
      (h₁.add (h₂.const_mul c)).const_mul (-(2 / c ^ 2))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun u hu ↦ by
    have := (sqrt_nonneg V).trans hu.le
    positivity) ht]
  simp [F]

/-- The tail of the square-root exponential at a nonnegative cutoff decays with half the
exponent. -/
theorem integral_Ioi_exp_neg_mul_sqrt_le {c V : ℝ} (hc : 0 < c) (hV : 0 ≤ V) :
    (∫ v in Ioi V, exp (-c * √v)) ≤ 4 / c ^ 2 * exp (-(c / 2) * √V) := by
  rw [integral_Ioi_exp_neg_mul_sqrt hc hV]
  set w := c / 2 * √V
  have hw : -c * √V = -(2 * w) := by ring
  have he : exp (-(c / 2) * √V) = exp w * exp (-(2 * w)) := by
    rw [← exp_add]
    congr 1
    ring
  have hw' : c * √V = 2 * w := by ring
  rw [hw, hw', he]
  have h₀ : 0 ≤ 2 / c ^ 2 * exp (-(2 * w)) := by positivity
  calc 2 / c ^ 2 * (1 + 2 * w) * exp (-(2 * w)) = 2 / c ^ 2 * exp (-(2 * w)) * (1 + 2 * w) := by
        ring
    _ ≤ 2 / c ^ 2 * exp (-(2 * w)) * (2 * exp w) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp w]) h₀
    _ = _ := by ring

/-- The majorant `t⁻¹ exp (-c √(log t))` of the prime number theorem error is integrable on
`(1, ∞)`. -/
theorem integrableOn_inv_mul_exp_neg_mul_sqrt_log {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * exp (-c * √(log t))) (Ioi 1) := by
  have h₀ := integrableOn_Ioi_exp_neg_mul_sqrt hc
  rw [← log_one] at h₀
  exact (integrableOn_comp_log_Ioi _ zero_lt_one).mpr h₀

/-- The tail of the majorant `t⁻¹ exp (-c √(log t))` above `y ≥ 1` is at most
`4 / c² · exp (-(c / 2) √(log y))`. -/
theorem integral_Ioi_inv_mul_exp_neg_mul_sqrt_log_le {c y : ℝ} (hc : 0 < c) (hy : 1 ≤ y) :
    (∫ t in Ioi y, t⁻¹ * exp (-c * √(log t))) ≤ 4 / c ^ 2 * exp (-(c / 2) * √(log y)) := by
  have h := integral_comp_log_Ioi (fun v ↦ exp (-c * √v)) (zero_lt_one.trans_le hy)
  simp only [smul_eq_mul] at h
  rw [h]
  exact integral_Ioi_exp_neg_mul_sqrt_le hc (log_nonneg hy)

end TauCeti
