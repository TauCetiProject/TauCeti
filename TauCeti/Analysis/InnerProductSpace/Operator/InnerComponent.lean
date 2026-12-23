/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The operator norm from scalar components

A real-linear map `A : G → F` into a real inner product space has, for every `z : F`, the scalar
component `⟪z, A ·⟫`, a real covector on `G`. The operator norm of `A` is the supremum of the norms
of these components over the closed unit ball of `F`
(`ContinuousLinearMap.norm_eq_sSup_norm_innerSL_comp`): each is at most `‖z‖ ‖A‖`, and testing
`A w` against the unit vector in its own direction recovers `‖A w‖`.

This reduces the operator norm of a vector-valued map to norms of real covectors. When `A` varies
in a family whose scalar components depend continuously on `z` and on the parameter, and the unit
ball of `F` is compact, the supremum is continuous in the parameter. For `F = ℂ` the components
are the real parts of the rotations `conj z * A` of a complex-valued covector.

## Main results

* `ContinuousLinearMap.norm_eq_sSup_norm_innerSL_comp`: `‖A‖ = sup_{‖z‖ ≤ 1} ‖⟪z, A ·⟫‖`.
-/

public section

open Metric
open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {G F : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- **The norm of a map into an inner product space from its scalar components.** The operator
norm of a real-linear map `A : G → F` into a real inner product space is the supremum, over the
closed unit ball of `F`, of the norms of the real covectors `⟪z, A ·⟫`. -/
theorem norm_eq_sSup_norm_innerSL_comp (A : G →L[ℝ] F) :
    ‖A‖ = sSup ((fun z : F ↦ ‖(innerSL ℝ z).comp A‖) '' closedBall 0 1) := by
  have hle {z : F} (hz : z ∈ closedBall (0 : F) 1) : ‖(innerSL ℝ z).comp A‖ ≤ ‖A‖ :=
    (opNorm_comp_le _ _).trans (by
      rw [innerSL_apply_norm]
      exact mul_le_of_le_one_left (norm_nonneg A) (mem_closedBall_zero_iff.1 hz))
  have hbdd : BddAbove ((fun z : F ↦ ‖(innerSL ℝ z).comp A‖) '' closedBall 0 1) :=
    ⟨‖A‖, by rintro _ ⟨z, hz, rfl⟩; exact hle hz⟩
  have h₀ : 0 ≤ sSup ((fun z : F ↦ ‖(innerSL ℝ z).comp A‖) '' closedBall 0 1) :=
    le_csSup_of_le hbdd ⟨0, mem_closedBall_self zero_le_one, rfl⟩ (norm_nonneg _)
  refine le_antisymm (A.opNorm_le_bound h₀ fun w ↦ ?_)
    (csSup_le ((nonempty_closedBall.2 zero_le_one).image _)
      (by rintro _ ⟨z, hz, rfl⟩; exact hle hz))
  rcases eq_or_ne (A w) 0 with h | h
  · rw [h, norm_zero]
    exact mul_nonneg h₀ (norm_nonneg w)
  -- Test `A w` against the unit vector in its own direction.
  have hz : ‖A w‖⁻¹ • A w ∈ closedBall (0 : F) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  calc ‖A w‖ = (innerSL ℝ (‖A w‖⁻¹ • A w)).comp A w := by
        rw [comp_apply, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 h), one_mul]
    _ ≤ ‖(innerSL ℝ (‖A w‖⁻¹ • A w)).comp A‖ * ‖w‖ :=
        (le_abs_self _).trans (((innerSL ℝ _).comp A).le_opNorm w)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨_, hz, rfl⟩) (norm_nonneg w)

end ContinuousLinearMap
