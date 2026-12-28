/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Contraction of the θ-method for linear systems

The θ-method for the linear system `u' = A u` with step `τ` is the recursion
`(1 - θ τ A) uₙ₊₁ = (1 + (1 - θ) τ A) uₙ`, with step matrix
`(1 - θ τ A)⁻¹ (1 + (1 - θ) τ A)`. For `θ = 0, 1/2, 1` it is the explicit Euler method, the
trapezoidal rule and the implicit Euler method. This file characterizes the matrices for which the
step matrix exists and has spectral norm at most `1`, by the inequality
`(1 - 2 θ) ‖A x‖² ≤ -2 Re ⟪A x, x⟫` for all `x` (with `τ` absorbed in `A`). The proof compares
`‖(1 + (1 - θ) A) x‖` with `‖(1 - θ A) x‖` and does not diagonalize `A`.

For the related Cayley contraction bound for bounded operators, corresponding to the
trapezoidal rule with step `τ = 2`, see
`ContinuousLinearMap.norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos`.

## Main results

* `Matrix.isUnit_and_norm_thetaStep_le_one_iff`: the step matrix of the θ-method exists and has
  spectral norm at most `1` if and only if `(1 - 2 θ) ‖A x‖² ≤ -2 Re ⟪A x, x⟫` for all `x`.

## References

* W. Hundsdorfer and J. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003: (6.19), p. 104, and (6.20) and
  Table 6.1, p. 105, for the heat equation, by an eigenvalue computation.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The step matrix `(1 - θ A)⁻¹ (1 + (1 - θ) A)` of the θ-method exists and has spectral norm at
most `1` if and only if `(1 - 2 θ) ‖A x‖² ≤ -2 Re ⟪A x, x⟫` for every vector `x`. For
`θ = 1/2` the condition says that the numerical range of `A` lies in the closed left half-plane. -/
theorem isUnit_and_norm_thetaStep_le_one_iff {A : Matrix n n 𝕜} {θ : ℝ} :
    (IsUnit (1 - θ • A) ∧ ‖(1 - θ • A)⁻¹ * (1 + (1 - θ) • A)‖ ≤ 1) ↔
      ∀ x : EuclideanSpace 𝕜 n, (1 - 2 * θ) * ‖toEuclideanCLM (𝕜 := 𝕜) A x‖ ^ 2 ≤
        -2 * RCLike.re ⟪toEuclideanCLM (𝕜 := 𝕜) A x, x⟫_𝕜 := by
  have hiff (x : EuclideanSpace 𝕜 n) := TauCeti.norm_add_smul_le_norm_sub_smul_iff (𝕜 := 𝕜)
    (1 - θ) θ x (toEuclideanCLM (𝕜 := 𝕜) A x)
  simp only [show (1 - θ) ^ 2 - θ ^ 2 = 1 - 2 * θ by ring, sub_add_cancel, mul_one] at hiff
  simp only [← hiff]
  have hP (x : EuclideanSpace 𝕜 n) : toEuclideanCLM (𝕜 := 𝕜) (1 + (1 - θ) • A) x =
      x + ((1 - θ : ℝ) : 𝕜) • toEuclideanCLM (𝕜 := 𝕜) A x := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_add, map_smul]
    simp
  have hQ (x : EuclideanSpace 𝕜 n) : toEuclideanCLM (𝕜 := 𝕜) (1 - θ • A) x =
      x - (θ : 𝕜) • toEuclideanCLM (𝕜 := 𝕜) A x := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_sub, map_smul]
    simp
  simp only [← hP, ← hQ]
  set P : Matrix n n 𝕜 := 1 + (1 - θ) • A with hPdef
  set Q : Matrix n n 𝕜 := 1 - θ • A with hQdef
  have hcomm : Commute P Q := by
    have h1 : Commute A Q := (Commute.one_right A).sub_right ((Commute.refl A).smul_right θ)
    exact (Commute.one_left Q).add_left (h1.smul_left (1 - θ))
  -- The step matrix maps `Q x` to `P x`, so the claim compares `P x` with `Q x`.
  have hstep (hu : IsUnit Q) (x : EuclideanSpace 𝕜 n) :
      toEuclideanCLM (𝕜 := 𝕜) (Q⁻¹ * P) (toEuclideanCLM (𝕜 := 𝕜) Q x) =
        toEuclideanCLM (𝕜 := 𝕜) P x := by
    rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc,
      nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).1 hu), Matrix.one_mul]
  rw [← l2_opNorm_toEuclideanCLM]
  refine ⟨fun ⟨hu, hn⟩ x ↦ ?_, fun h ↦ ?_⟩
  · rw [← hstep hu x]
    exact ContinuousLinearMap.le_of_opNorm_le _ hn _ |>.trans_eq (one_mul _)
  · -- If `Q x = 0` then `P x = 0`, so `A x = P x - Q x = 0` and `x = Q x + θ A x = 0`.
    have hinj (x : EuclideanSpace 𝕜 n) (hx : toEuclideanCLM (𝕜 := 𝕜) Q x = 0) : x = 0 := by
      have hPx : toEuclideanCLM (𝕜 := 𝕜) P x = 0 := by simpa [hx] using h x
      have hA : A = P - Q := by rw [hPdef, hQdef, sub_smul, one_smul]; abel
      have hAx : toEuclideanCLM (𝕜 := 𝕜) A x = 0 := by
        rw [hA, map_sub, _root_.sub_apply, hPx, hx, sub_zero]
      rwa [hQ, hAx, smul_zero, sub_zero] at hx
    have hu : IsUnit Q := mulVec_injective_iff_isUnit.1 <|
      (injective_iff_map_eq_zero Q.mulVecLin).2 fun v hv ↦ by
        simpa using hinj (WithLp.toLp 2 v) (by
          rw [toEuclideanCLM_toLp, ← mulVecLin_apply, hv, WithLp.toLp_zero])
    refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, toEuclideanCLM (𝕜 := 𝕜) Q x = y :=
      LinearMap.surjective_of_injective
        (f := (toEuclideanCLM (𝕜 := 𝕜) Q).toLinearMap) ((injective_iff_map_eq_zero _).2 hinj) y
    rw [hstep hu x, one_mul]
    exact h x

end Matrix
