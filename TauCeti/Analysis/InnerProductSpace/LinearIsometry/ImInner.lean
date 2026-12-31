/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The imaginary part of `⟪u, U u⟫` for a linear isometry

For a linear isometry `U` of a finite-dimensional inner product space, the imaginary part of
`⟪u, U u⟫` vanishes at the fixed vectors of `U`. This file shows that it is bounded by a multiple
of the square of the displacement `‖U u - u‖`.

## Main results

* `LinearIsometry.exists_abs_im_inner_apply_le`: `|im ⟪u, U u⟫| ≤ C * ‖U u - u‖ ^ 2`.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a linear isometry `U` of a finite-dimensional inner product space, the imaginary part of
`⟪u, U u⟫` is at most a constant times the square of the displacement `‖U u - u‖`. -/
theorem LinearIsometry.exists_abs_im_inner_apply_le [FiniteDimensional 𝕜 E] (U : E →ₗᵢ[𝕜] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, |RCLike.im ⟪u, U u⟫_𝕜| ≤ C * ‖U u - u‖ ^ 2 := by
  have := FiniteDimensional.completeSpace 𝕜 E
  -- `S u = U u - u` has a preimage of norm at most `C * ‖S u‖`.
  let S : E →ₗ[𝕜] E := U.toLinearMap - LinearMap.id
  have hS (v : E) : S v = U v - v := by simp [S]
  have := FiniteDimensional.completeSpace 𝕜 (LinearMap.range S)
  obtain ⟨C, hC, h⟩ := (LinearMap.toContinuousLinearMap S.rangeRestrict).exists_preimage_norm_le
    S.surjective_rangeRestrict
  refine ⟨C, hC.le, fun u ↦ ?_⟩
  obtain ⟨x, hx, hxn⟩ := h (S.rangeRestrict u)
  have hxu : U x - x = U u - u := by
    rw [← hS, ← hS]
    simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.codRestrict_apply] using
      congrArg Subtype.val hx
  have hxn' : ‖x‖ ≤ C * ‖U u - u‖ := by
    simpa only [← Submodule.norm_coe, LinearMap.codRestrict_apply, hS] using hxn
  -- The difference `u - x` is fixed by `U`, so it does not contribute to the imaginary part.
  have hw : U (u - x) = u - x := by rw [map_sub, sub_eq_sub_iff_sub_eq_sub, hxu]
  have h1 : ⟪u, U u⟫_𝕜 =
      ⟪u - x, u - x⟫_𝕜 + (⟪u - x, x⟫_𝕜 + ⟪x, u - x⟫_𝕜) + (⟪x, x⟫_𝕜 + ⟪x, U x - x⟫_𝕜) := by
    have h2 : ⟪u - x, U x⟫_𝕜 = ⟪u - x, x⟫_𝕜 := by
      rw [← U.inner_map_map (u - x) x, hw]
    calc ⟪u, U u⟫_𝕜 = ⟪(u - x) + x, U (u - x) + U x⟫_𝕜 := by rw [← map_add, sub_add_cancel]
      _ = _ := by
        rw [hw, inner_add_left, inner_add_right, inner_add_right, h2, inner_sub_right x (U x)]
        ring
  have h3 : RCLike.im ⟪u, U u⟫_𝕜 = RCLike.im ⟪x, U x - x⟫_𝕜 := by
    rw [h1, map_add, map_add, map_add, map_add, inner_self_im, inner_self_im,
      inner_im_symm (u - x) x]
    ring
  calc |RCLike.im ⟪u, U u⟫_𝕜| ≤ ‖x‖ * ‖U x - x‖ := by
        rw [h3]
        exact (RCLike.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ C * ‖U u - u‖ * ‖U u - u‖ := by
        rw [hxu]
        gcongr
    _ = C * ‖U u - u‖ ^ 2 := by ring
