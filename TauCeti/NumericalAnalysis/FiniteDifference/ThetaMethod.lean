/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.TridiagonalToeplitz
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stability of the θ-method

The θ-method for the linear system `u' = A u` with step `τ` is the recursion
`(1 - θ τ A) uₙ₊₁ = (1 + (1 - θ) τ A) uₙ`, with step matrix
`(1 - θ τ A)⁻¹ (1 + (1 - θ) τ A)`. For `θ = 0, 1/2, 1` it is the explicit Euler method, the
trapezoidal rule and the implicit Euler method. This file characterizes the matrices for which the
step matrix exists and has spectral norm at most `1`, by the inequality
`(1 - 2 θ) ‖A x‖² ≤ -2 Re ⟪A x, x⟫` for all `x` (with `τ` absorbed in `A`).

The result is applied to the Dirichlet problem for the heat equation `u_t = d u_xx`,
semi-discretized by second differences on a grid of mesh `h` with `m` interior points. Here
`A = (d / h²) tridiag(1, -2, 1)`, and with `T = tridiag(1, -2, 1)` one has `‖T x‖² ≤ -4 ⟪T x, x⟫`:
this says that the eigenvalues of `T` lie in `[-4, 0]`. Hence all powers of the step matrix are
bounded by `1` if `0 ≤ d τ` and `d τ (2 - 4 θ) ≤ h²`. For `θ ≥ 1/2` and `d ≥ 0`, every step
`τ ≥ 0` satisfies both conditions.

## Main results

* `Matrix.isUnit_and_norm_thetaStep_le_one_iff`: the step matrix of the θ-method exists and has
  spectral norm at most `1` if and only if `(1 - 2 θ) ‖A x‖² ≤ -2 Re ⟪A x, x⟫` for all `x`.
* `TauCeti.norm_thetaStep_pow_le_one`: stability of the θ-method for the heat equation with
  Dirichlet boundary conditions.

## References

* W. Hundsdorfer and J. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003: (6.19), p. 104, and (6.20) and
  Table 6.1, p. 105.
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
  simp only [← norm_add_smul_le_norm_sub_smul_iff]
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

namespace TauCeti

open Matrix

/-- **Stability of the θ-method for the heat equation with Dirichlet boundary conditions.** Let
`A = (d / h²) tridiag(1, -2, 1)` be the second-difference matrix of order `m` with `d τ ≥ 0`. If
`d τ (2 - 4 θ) ≤ h²`, then `1 - θ τ A` is invertible, and every power of the step matrix
`(1 - θ τ A)⁻¹ (1 + (1 - θ) τ A)` has spectral norm at most `1`. For `θ ≥ 1/2` the condition on
the step holds for every `τ`. For `h = 0` the matrix `A` is zero, as `d / 0 = 0`. -/
theorem norm_thetaStep_pow_le_one (m : ℕ) {d h τ θ : ℝ} (hdτ : 0 ≤ d * τ)
    (hstep : d * τ * (2 - 4 * θ) ≤ h ^ 2) :
    IsUnit ((1 : Matrix (Fin m) (Fin m) ℝ) - (θ * τ * d / h ^ 2) • tridiagonalToeplitz m (-2) 1) ∧
      ∀ k : ℕ, ‖(((1 : Matrix (Fin m) (Fin m) ℝ) -
          (θ * τ * d / h ^ 2) • tridiagonalToeplitz m (-2) 1)⁻¹ *
          (1 + ((1 - θ) * τ * d / h ^ 2) • tridiagonalToeplitz m (-2) 1)) ^ k‖ ≤ 1 := by
  set T := tridiagonalToeplitz m (-2 : ℝ) 1
  set r := d * τ / h ^ 2 with hr
  have hr0 : 0 ≤ r := div_nonneg hdτ (sq_nonneg h)
  have hr1 : r * (2 - 4 * θ) ≤ 1 := by
    rw [hr, div_mul_eq_mul_div]
    exact div_le_one_of_le₀ hstep (sq_nonneg h)
  have h1 : θ * τ * d / h ^ 2 = θ * r := by rw [hr]; ring
  have h2 : (1 - θ) * τ * d / h ^ 2 = (1 - θ) * r := by rw [hr]; ring
  rw [h1, h2, ← smul_smul, ← smul_smul]
  obtain ⟨hu, hn⟩ := (isUnit_and_norm_thetaStep_le_one_iff (A := r • T) (θ := θ)).2 fun x ↦ by
    have hT := norm_sq_tridiagonalToeplitz_neg_two_one_le m x
    simp only [map_smul, _root_.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, RCLike.re_to_real]
    set q := ⟪toEuclideanCLM (𝕜 := ℝ) T x, x⟫_ℝ
    set N := ‖toEuclideanCLM (𝕜 := ℝ) T x‖ ^ 2
    have hN : 0 ≤ N := sq_nonneg _
    have hrN : 0 ≤ r * N := mul_nonneg hr0 hN
    have := mul_le_mul_of_nonneg_right hr1 hrN
    have := mul_le_mul_of_nonneg_left hT hr0
    linarith
  exact ⟨hu, fun k ↦ (l2_opNorm_pow_le _ k).trans (pow_le_one₀ (norm_nonneg _) hn)⟩

end TauCeti
