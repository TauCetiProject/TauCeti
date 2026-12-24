/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Powers of finite `ℓᵖ` families

For a finite family `σ`, an exponent `0 < p ≤ ∞` and `r ≥ 0`, the family of the powers
`‖σ i‖ ^ r` has `ℓ^q` norm `‖σ‖_p ^ r` at the exponent `q = p / r`, with `q = ∞` when `r = 0`.
Hence every family `w` with `‖w i‖ ≤ ‖σ i‖ ^ r` has `ℓ^q` norm at most `‖σ‖_p ^ r`
(`PiLp.norm_toLp_le_norm_toLp_rpow`).

This is the bound on the boundary lines of the analytic families `σ ↦ σ ^ (1 + (z - θ) k)` in
complex interpolation of `ℓᵖ`-type norms, where `1 / q = (1 + (re z - θ) k) / p`.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι α β : Type*} [Fintype ι] [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
  {p q : ℝ≥0∞}

/-- If `‖w i‖ ≤ ‖σ i‖ ^ r` with `r ≥ 0`, and `1 / q = r / p` with `p ≠ 0`, then
`‖w‖_q ≤ ‖σ‖_p ^ r`. For `r = 0` or `p = ∞` the exponent `q` is `∞`. -/
theorem norm_toLp_le_norm_toLp_rpow (hp₀ : p ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hq : q⁻¹ = ENNReal.ofReal r * p⁻¹) {σ : ι → α} {w : ι → β}
    (hwσ : ∀ i, ‖w i‖ ≤ ‖σ i‖ ^ r) : ‖WithLp.toLp q w‖ ≤ ‖WithLp.toLp p σ‖ ^ r := by
  rcases hr.eq_or_lt with rfl | hr₀
  · -- `q = ∞`, and every entry has norm at most `‖σ i‖ ^ 0 = 1`
    obtain rfl : q = ∞ := by simpa using hq
    rw [Real.rpow_zero, PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ by simpa using hwσ i) zero_le_one
  rcases eq_or_ne p ∞ with rfl | hp
  · -- `q = ∞`, and `‖σ i‖ ≤ ‖σ‖_∞`
    obtain rfl : q = ∞ := by simpa using hq
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ (hwσ i).trans ?_) (Real.rpow_nonneg (norm_nonneg _) r)
    exact Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (WithLp.toLp ∞ σ) i) hr
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp₀
  have hq₀ : q ≠ 0 := by
    rw [← ENNReal.inv_ne_top, hq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpinv
  have hq_top : q ≠ ∞ := by
    rw [← ENNReal.inv_ne_zero, hq]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hr₀).ne' (ENNReal.inv_ne_zero.2 hp)
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq_top
  -- `q r = p`
  have hqp : q.toReal * r = p.toReal := by
    have h := congrArg ENNReal.toReal hq
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr₀.le,
      ENNReal.toReal_inv] at h
    field_simp at h
    linarith
  calc ‖WithLp.toLp q w‖ ≤ ‖WithLp.toLp q fun i ↦ ‖σ i‖ ^ r‖ :=
        PiLp.norm_mono fun i ↦ by
          simpa [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (σ i)) r)] using hwσ i
    _ = ‖WithLp.toLp p σ‖ ^ r := by
        rw [← Real.rpow_left_inj (PiLp.norm_nonneg' _)
          (Real.rpow_nonneg (PiLp.norm_nonneg' _) r) hqr.ne', norm_rpow_eq_sum hqr,
          ← Real.rpow_mul (PiLp.norm_nonneg' _), mul_comm r, hqp, norm_rpow_eq_sum hpr]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (σ i)) r),
          ← Real.rpow_mul (norm_nonneg (σ i)), mul_comm r, hqp]

end PiLp
