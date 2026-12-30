/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Bregman

/-!
# The least-squares objective

The excess of the squared residual over its optimal value measures the distance of the
fitted value from the projection of the data onto the range. For a bounded operator on
real Hilbert spaces the gradient is the adjoint applied to the residual.
-/

public section

open InnerProductSpace Set TauCeti
open scoped NNReal RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F]

/-- For a projectable range, the least-squares gap is half the squared distance from the
fitted value to the projection of the data. -/
theorem LinearMap.leastSquares_sub_iInf {𝕜 M : Type*} [RCLike 𝕜]
    [AddCommMonoid M] [Module 𝕜 M] [InnerProductSpace 𝕜 F]
    (A : M →ₗ[𝕜] F) [A.range.HasOrthogonalProjection] (b : F) (x : M) :
    ‖A x - b‖ ^ 2 / 2 - (⨅ y, ‖A y - b‖ ^ 2 / 2) =
      ‖A x - A.range.starProjection b‖ ^ 2 / 2 := by
  have split (z : M) : ‖A z - b‖ ^ 2 =
      ‖A z - A.range.starProjection b‖ ^ 2 + ‖A.rangeᗮ.starProjection b‖ ^ 2 := by
    have hp : A.range.starProjection (A z) = A z :=
      A.range.starProjection_eq_self_iff.mpr (A.mem_range_self z)
    have hq : A.rangeᗮ.starProjection (A z) = 0 := by simp [hp]
    simpa only [map_sub, hp, hq, zero_sub, norm_neg] using
      A.range.norm_sq_eq_add_norm_sq_starProjection (A z - b)
  obtain ⟨z, hz⟩ := A.range.starProjection_apply_mem b
  have infimum : (⨅ y, ‖A y - b‖ ^ 2 / 2) = ‖A.rangeᗮ.starProjection b‖ ^ 2 / 2 := by
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun y ↦ ?_) fun r hr ↦ ⟨z, ?_⟩
    · rw [split]
      linarith [sq_nonneg ‖A y - A.range.starProjection b‖]
    · rw [split, hz]
      simpa using hr
  rw [infimum, split]
  ring

/-- The least-squares objective is convex on any real module. -/
theorem LinearMap.convexOn_leastSquares {E' F' : Type*} [AddCommMonoid E'] [Module ℝ E']
    [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : E' →ₗ[ℝ] F') (b : F') :
    ConvexOn ℝ univ (fun x ↦ ‖A x - b‖ ^ 2 / 2) := by
  letI : AddCommGroup E' := Module.addCommMonoidToAddCommGroup ℝ
  have h := (convexOn_mul_norm_sq_add (E := F') convex_univ
    (by norm_num : (0 : ℝ) ≤ 1) 0).comp_affineMap
      (A.toAffineMap - AffineMap.const ℝ E' b)
  rw [preimage_univ] at h
  refine h.congr fun x _ ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    AffineMap.const_apply]
  ring

/-- A least-squares objective is smooth with constant the square of the operator norm.
Neither the domain nor the codomain needs to be complete. -/
theorem ContinuousLinearMap.lipschitzSmoothWith_leastSquares {E' F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (A : E' →L[ℝ] F) (b : F) :
    LipschitzSmoothWith ℝ (‖A‖₊ ^ 2) (fun x ↦ ‖A x - b‖ ^ 2 / 2) := by
  have hnorm (z : F) : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2 / 2) ((innerSL ℝ) z) z := by
    simpa only [div_mul_eq_mul_div, one_mul, one_smul] using
      TauCeti.hasFDerivAt_div_two_mul_norm_sq 1 z
  have hd (x : E') : HasFDerivAt (fun y : E' ↦ ‖A y - b‖ ^ 2 / 2)
      ((innerSL ℝ) (A x - b) ∘SL A) x := by
    simpa only [Function.comp_def] using
      (hnorm (A x - b)).comp x ((A.hasFDerivAt (x := x)).sub_const b)
  refine ⟨fun x ↦ (hd x).differentiableAt, fun x y ↦ ?_⟩
  have hr : ‖A y - b‖ ^ 2 / 2 - ‖A x - b‖ ^ 2 / 2 -
      fderiv ℝ (fun x ↦ ‖A x - b‖ ^ 2 / 2) x (y - x) = ‖A (y - x)‖ ^ 2 / 2 := by
    have h := bregmanDiv_norm_sq_div_two (A y - b) (A x - b)
    rw [bregmanDiv_def, sub_sub_sub_cancel_right, ← map_sub, (hnorm (A x - b)).fderiv] at h
    rw [(hd x).fderiv, comp_apply]
    exact h
  rw [hr, Real.norm_of_nonneg (by positivity), dist_eq_norm, norm_sub_rev x y,
    NNReal.coe_pow, coe_nnNorm]
  have h := A.le_opNorm (y - x)
  calc
    ‖A (y - x)‖ ^ 2 / 2 ≤ (‖A‖ * ‖y - x‖) ^ 2 / 2 := by gcongr
    _ = ‖A‖ ^ 2 / 2 * ‖y - x‖ ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The least-squares gradient is the adjoint applied to the residual. -/
theorem ContinuousLinearMap.hasGradientAt_leastSquares (A : E →L[ℝ] F) (b : F) (x : E) :
    HasGradientAt (fun y ↦ ‖A y - b‖ ^ 2 / 2) (A.adjoint (A x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp_rw [div_eq_mul_inv]
  refine (((A.hasFDerivAt.sub_const b).norm_sq).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]
