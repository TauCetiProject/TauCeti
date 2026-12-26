/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The complex logarithm near zero

The principal logarithm has real part `Real.log ‖z‖` and imaginary part `arg z ∈ (-π, π]`, so
`‖log z‖ ≤ |Real.log ‖z‖| + π` everywhere. Combined with the real limit `t log t → 0` as `t → 0`,
this shows that `z log z → 0` as `z → 0` in `ℂ`, from every direction, including along the branch
cut. This is the estimate that makes a logarithmic singularity `log z · f(z)` negligible when
`f(z) = O(z)` near `0` (for instance when `f` is differentiable at `0` with `f 0 = 0`).

## Main results

* `Complex.norm_log_le_abs_log_norm_add_pi`: `‖log z‖ ≤ |Real.log ‖z‖| + π`.
* `Complex.tendsto_log_nhdsNE_zero`: `log z → ∞` as `z → 0`, `z ≠ 0`.
* `Complex.tendsto_mul_log_nhds_zero`: `z log z → 0` as `z → 0`.
* `Complex.eq_zero_of_tendsto_mul_log_nhdsGT_zero`: if `c log t` converges as `t → 0⁺`, then
  `c = 0`.
-/

public section

open Filter Topology

namespace Complex

/-- The principal logarithm is bounded in norm by the absolute value of its real part
`Real.log ‖z‖` plus `π`, the largest possible absolute value of its imaginary part `arg z`. -/
theorem norm_log_le_abs_log_norm_add_pi (z : ℂ) : ‖log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have h := norm_le_abs_re_add_abs_im (log z)
  rw [log_re, log_im] at h
  linarith [abs_arg_le_pi z]

/-- The principal logarithm tends to infinity in norm at `0`. -/
theorem tendsto_log_nhdsNE_zero : Tendsto log (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun z ↦ ?_)
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero))
  rw [Function.comp_apply, Function.comp_apply, ← log_re]
  exact (neg_le_abs _).trans (abs_re_le_norm _)

/-- The product `z log z` of a complex number with its principal logarithm tends to `0` as
`z → 0` (its value at `0` is `0`, since `log 0 = 0`). -/
theorem tendsto_mul_log_nhds_zero : Tendsto (fun z : ℂ ↦ z * log z) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous fun z : ℂ ↦ |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ :=
    ((Real.continuous_mul_log.comp continuous_norm).abs).add (continuous_const.mul continuous_norm)
  have hlim := hcont.tendsto 0
  simp only [norm_zero, zero_mul, abs_zero, mul_zero, add_zero] at hlim
  refine squeeze_zero_norm (fun z ↦ ?_) hlim
  rw [norm_mul, abs_mul, abs_norm, mul_comm Real.pi, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_log_le_abs_log_norm_add_pi z) (norm_nonneg z)

/-- A logarithmic singularity cannot be cancelled by a constant factor: if `c log t` converges as
`t → 0⁺`, then `c = 0`. -/
theorem eq_zero_of_tendsto_mul_log_nhdsGT_zero {c d : ℂ}
    (h : Tendsto (fun t : ℝ ↦ c * (Real.log t : ℂ)) (𝓝[>] 0) (𝓝 d)) : c = 0 := by
  by_contra hne
  have h := (continuous_re.tendsto _).comp (h.const_mul c⁻¹)
  refine not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ (h.congr fun t ↦ ?_)
  simp [← mul_assoc, inv_mul_cancel₀ hne]

end Complex
