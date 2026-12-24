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
The rescaling step itself is `ENNReal.le_mul_of_forall_enorm_mul_le`: a value `e` is at most `D s`
once `‖c‖ₑ e ≤ D` for every scalar `c` normalizing a nonzero finite `s` to `‖c‖ₑ s = 1`.
-/

public section

open scoped ENNReal

/-- **Rescaling to norm one.** Let `s` be a nonzero finite element of `ℝ≥0∞`. If `‖c‖ₑ e ≤ D`
for every scalar `c` of `𝕜 = ℝ` or `ℂ` with `‖c‖ₑ s = 1`, then `e ≤ D s`. -/
theorem ENNReal.le_mul_of_forall_enorm_mul_le (𝕜 : Type*) [RCLike 𝕜] {s e D : ℝ≥0∞}
    (h0 : s ≠ 0) (hs : s ≠ ∞) (h : ∀ c : 𝕜, ‖c‖ₑ * s = 1 → ‖c‖ₑ * e ≤ D) : e ≤ D * s := by
  have ht : ‖((s.toReal⁻¹ : ℝ) : 𝕜)‖ₑ = s⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hs), ENNReal.ofReal_toReal hs]
  have h1 := h _ (by rw [ht, ENNReal.inv_mul_cancel h0 hs])
  rw [ht] at h1
  calc e = s * (s⁻¹ * e) := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hs, one_mul]
    _ ≤ s * D := by gcongr
    _ = D * s := mul_comm _ _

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
  -- Rescale `x` into the unit ball of `N`.
  refine ENNReal.le_mul_of_forall_enorm_mul_le 𝕜 hc hx fun t ht ↦ ?_
  rw [← hN', ← map_smul]
  exact hS _ (by rw [hN, ht])
