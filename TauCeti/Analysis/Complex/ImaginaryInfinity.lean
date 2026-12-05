/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Paths to imaginary infinity

The path `w + i/(cY)` tends to imaginary infinity as `Y → 0⁺` for every complex shift `w`
and positive real scale `c`.
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- As `Y → 0⁺`, the point `w + i / (cY)` tends to `i∞`, for `c > 0`. -/
theorem tendsto_add_I_div_nhdsGT_zero (w : ℂ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Y : ℝ ↦ w + I / (c * Y)) (𝓝[>] 0) (comap im atTop) := by
  refine tendsto_comap_iff.2 ?_
  have : (fun Y : ℝ ↦ (w + I / (c * Y)).im) = fun Y ↦ w.im + c⁻¹ * Y⁻¹ := by
    ext Y
    rw [add_im, ← ofReal_mul, div_ofReal_im, I_im, one_div, mul_inv]
  rw [Function.comp_def, this]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 hc))

end TauCeti
