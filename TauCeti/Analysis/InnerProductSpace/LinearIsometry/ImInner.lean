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

For a linear isometry `U` of an inner product space, the imaginary part of `⟪u, U u⟫` vanishes at
the fixed vectors of `U`. This file shows that it is bounded by a multiple of the square of the
displacement `‖U u - u‖` if the space is complete and `U - 1` has closed range, in particular in
finite dimension.

## Main results

* `LinearIsometry.exists_abs_im_inner_apply_le_of_isClosed_range`:
  `|im ⟪u, U u⟫| ≤ C * ‖U u - u‖ ^ 2` if `U - 1` has closed range.
* `LinearIsometry.exists_abs_im_inner_apply_le`: the finite-dimensional case.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a linear isometry `U` of a Hilbert space such that `U - 1` has closed range, the imaginary
part of `⟪u, U u⟫` is at most a constant times the square of the displacement `‖U u - u‖`. The
closed range is needed: the bound fails for a diagonal unitary map with eigenvalues `exp (i / n)`.
-/
theorem LinearIsometry.exists_abs_im_inner_apply_le_of_isClosed_range [CompleteSpace E]
    (U : E →ₗᵢ[𝕜] E) (hU : IsClosed (Set.range fun u ↦ U u - u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, |RCLike.im ⟪u, U u⟫_𝕜| ≤ C * ‖U u - u‖ ^ 2 := by
  -- `S u = U u - u` has a preimage of norm at most `C * ‖S u‖`.
  let S : E →L[𝕜] E := U.toContinuousLinearMap - .id 𝕜 E
  have hS (v : E) : S v = U v - v := by simp [S]
  have hcl : IsClosed (S.range : Set E) := by
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe, funext hS]
  have := hcl.completeSpace_coe
  obtain ⟨C, hC, h⟩ := S.rangeRestrict.exists_preimage_norm_le
    S.toLinearMap.surjective_rangeRestrict
  refine ⟨C, hC.le, fun u ↦ ?_⟩
  obtain ⟨x, hx, hxn⟩ := h (S.rangeRestrict u)
  have hxu : U x - x = U u - u := by
    rw [← hS, ← hS]
    exact congrArg Subtype.val hx
  have hxn' : ‖x‖ ≤ C * ‖U u - u‖ := by
    rw [← hS]
    exact hxn
  -- The difference `u - x` is fixed by `U`, so it is orthogonal to the range of `U - 1`.
  have hw : U (u - x) = u - x := by rw [map_sub, sub_eq_sub_iff_sub_eq_sub, hxu]
  have horth : ⟪u - x, U x - x⟫_𝕜 = 0 := by
    rw [inner_sub_right, ← U.inner_map_map (u - x) x, hw, sub_self]
  have h3 : RCLike.im ⟪u, U u⟫_𝕜 = RCLike.im ⟪x, U x - x⟫_𝕜 := by
    rw [inner_sub_left, sub_eq_zero, hxu, inner_sub_right] at horth
    rw [hxu, ← horth, map_sub, inner_self_im, sub_zero]
  calc |RCLike.im ⟪u, U u⟫_𝕜| ≤ ‖x‖ * ‖U x - x‖ := by
        rw [h3]
        exact (RCLike.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ C * ‖U u - u‖ * ‖U u - u‖ := by
        rw [hxu]
        gcongr
    _ = C * ‖U u - u‖ ^ 2 := by ring

/-- For a linear isometry `U` of a finite-dimensional inner product space, the imaginary part of
`⟪u, U u⟫` is at most a constant times the square of the displacement `‖U u - u‖`. -/
theorem LinearIsometry.exists_abs_im_inner_apply_le [FiniteDimensional 𝕜 E] (U : E →ₗᵢ[𝕜] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, |RCLike.im ⟪u, U u⟫_𝕜| ≤ C * ‖U u - u‖ ^ 2 := by
  have := FiniteDimensional.completeSpace 𝕜 E
  let S : E →ₗ[𝕜] E := U.toLinearMap - LinearMap.id
  have hS : ⇑S = fun u ↦ U u - u := funext fun u ↦ by simp [S]
  refine U.exists_abs_im_inner_apply_le_of_isClosed_range ?_
  rw [← hS, ← LinearMap.coe_range]
  exact Submodule.isClosed_of_finiteDimensional _
