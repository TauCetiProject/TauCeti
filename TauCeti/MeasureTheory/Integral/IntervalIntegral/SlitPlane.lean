/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.SlitPlane

/-!
# Interval integrability of slit-plane kernels

For `z` in the slit plane, the pole of `1/(t + z)` lies outside each `[0, T]` with `T ≥ 0`.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- Dividing by `t + z` preserves interval integrability on `[0, T]`
when `z` belongs to the slit plane. -/
theorem intervalIntegrable_div_add_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {h : ℝ → ℂ}
    {T : ℝ} (hh : IntervalIntegrable h volume 0 T) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ h t / (t + z)) volume 0 T := by
  simp only [div_eq_mul_inv]
  refine hh.mul_continuousOn (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_)
  rw [uIcc_of_le hT] at ht
  exact slitPlane_ne_zero (ofReal_add_mem_slitPlane hz ht.1)

end TauCeti
