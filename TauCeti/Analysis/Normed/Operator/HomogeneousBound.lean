/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Unit-ball bounds of linear maps are homogeneous

An operator norm defined as a supremum over a unit ball is often taken with respect to
functionals other than the norms of the spaces the operator acts on, for instance `Lᵖ` seminorms
on a space of `Lq` functions. This file records the rescaling argument showing that such a bound is
still homogeneous: if `T` is a linear map over `𝕜 = ℝ` or `ℂ` and `N`, `N'` are absolutely
homogeneous `ℝ≥0∞`-valued functionals, `N` definite, then a bound `N' (T x) ≤ S` on the unit ball
of `N` gives `N' (T x) ≤ S * N x` whenever `N x` is finite (`LinearMap.le_mul_of_forall_le_one`).
-/

public section

open scoped ENNReal

/-- **Unit-ball bounds of linear maps are homogeneous.** Let `T : E → F` be a linear map over
`𝕜 = ℝ` or `ℂ`, and measure `E` and `F` by absolutely homogeneous `ℝ≥0∞`-valued functionals `N`
and `N'`, with `N` definite. If `N' (T x) ≤ S` whenever `N x ≤ 1`, then `N' (T x) ≤ S N x` for
every `x` with `N x < ∞`. -/
theorem LinearMap.le_mul_of_forall_le_one {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] (T : E →ₗ[𝕜] F) {N : E → ℝ≥0∞} {N' : F → ℝ≥0∞}
    (hN : ∀ (c : 𝕜) x, N (c • x) = ‖c‖ₑ * N x) (hN0 : ∀ x, N x = 0 → x = 0)
    (hN' : ∀ (c : 𝕜) y, N' (c • y) = ‖c‖ₑ * N' y) {S : ℝ≥0∞}
    (hS : ∀ x, N x ≤ 1 → N' (T x) ≤ S) {x : E} (hx : N x ≠ ∞) :
    N' (T x) ≤ S * N x := by
  by_cases hc : N x = 0
  · have h0 : N' 0 = 0 := by simpa using hN' 0 0
    rw [hN0 x hc, map_zero, h0]
    exact zero_le
  -- Rescale `x` by `t = 1 / N x` into the unit ball.
  set t : 𝕜 := ((((N x).toReal)⁻¹ : ℝ) : 𝕜)
  have ht : ‖t‖ₑ = (N x)⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hc hx), ENNReal.ofReal_toReal hx]
  have h1 := hS (t • x) (by rw [hN, ht, ENNReal.inv_mul_cancel hc hx])
  rw [map_smul, hN', ht] at h1
  calc N' (T x) = N x * ((N x)⁻¹ * N' (T x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc hx, one_mul]
    _ ≤ N x * S := by gcongr
    _ = S * N x := mul_comm _ _
