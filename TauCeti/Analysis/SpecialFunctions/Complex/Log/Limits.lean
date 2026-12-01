/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds

/-!
# Limits of the complex principal logarithm

If `g : ℂ → ℂ` satisfies `g z = O(z)` as `z → 0` (in particular `f z - f 0` when `f : ℂ → ℂ` is
differentiable at `0`), then `g z * Complex.log z → 0` as `z → 0`.

## Main results

* `Complex.tendsto_mul_log_zero_of_isBigO`: if `g =O[𝓝 0] id`, then
  `g z * Complex.log z → 0` as `z → 0`.
* `Complex.tendsto_sub_mul_log_zero`: if `f` is differentiable at `0`, then
  `(f z - f 0) * Complex.log z → 0` as `z → 0`.
-/

public section

open Filter Topology

namespace Complex

/-- If `g : ℂ → ℂ` satisfies `g z = O(z)` as `z → 0`, then `g z * Complex.log z → 0` as
`z → 0`. -/
theorem tendsto_mul_log_zero_of_isBigO {g : ℂ → ℂ} (hg : g =O[𝓝 0] id) :
    Tendsto (fun z : ℂ ↦ g z * Complex.log z) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hbound⟩ := hg.bound
  have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ * |Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
    have h0 := (Real.continuous_mul_log.abs.tendsto 0).comp
      (by simpa using continuous_norm.tendsto (0 : ℂ) : Tendsto norm (𝓝 (0 : ℂ)) (𝓝 0))
    simpa [Function.comp_def, abs_mul, abs_norm] using h0
  have h2 : Tendsto (fun z : ℂ ↦ Real.pi * ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi)).mul (continuous_norm.tendsto (0 : ℂ))
  have hnorm : Tendsto (fun z : ℂ ↦ C * (‖z‖ * |Real.log ‖z‖| + Real.pi * ‖z‖)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (h1.add h2)
  refine squeeze_zero_norm' ?_ hnorm
  filter_upwards [hbound] with z hz
  rw [norm_mul]
  have hlog : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi :=
    (Complex.norm_log_le_abs_log_norm_add_abs_arg z).trans (add_le_add le_rfl (abs_arg_le_pi z))
  calc
    ‖g z‖ * ‖Complex.log z‖
        ≤ (C * ‖z‖) * (|Real.log ‖z‖| + Real.pi) :=
      mul_le_mul hz hlog (norm_nonneg _) ((norm_nonneg _).trans hz)
    _ = C * (‖z‖ * |Real.log ‖z‖| + Real.pi * ‖z‖) := by ring

/-- If `f : ℂ → ℂ` is differentiable at `0`, then `(f z - f 0) * Complex.log z → 0` as
`z → 0`. -/
theorem tendsto_sub_mul_log_zero {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    Tendsto (fun z : ℂ ↦ (f z - f 0) * Complex.log z) (𝓝 0) (𝓝 0) :=
  tendsto_mul_log_zero_of_isBigO (hf.isBigO_sub.congr_right fun _ ↦ sub_zero _)

end Complex
