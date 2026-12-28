/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.TridiagonalToeplitz
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.NumericalAnalysis.TimeStepping.ThetaMethod

/-!
# Stability of the θ-method for the heat equation

The θ-method for a linear system `u' = A u` with step `τ` has the step matrix
`(1 - θ τ A)⁻¹ (1 + (1 - θ) τ A)`. By `Matrix.isUnit_and_norm_thetaStep_le_one_iff` it exists and
has spectral norm at most `1` exactly when `(1 - 2 θ) ‖A x‖² ≤ -2 Re ⟪A x, x⟫` for all `x` (with
`τ` absorbed in `A`).

This file applies the criterion to the Dirichlet problem for the heat equation `u_t = d u_xx`,
semi-discretized by second differences on a grid of mesh `h` with `m` interior points. Here
`A = (d / h²) tridiag(1, -2, 1)`, and with `T = tridiag(1, -2, 1)` one has `‖T x‖² ≤ -4 ⟪T x, x⟫`:
this says that the eigenvalues of `T` lie in `[-4, 0]`. Hence all powers of the step matrix are
bounded by `1` if `0 ≤ d τ` and `d τ (2 - 4 θ) ≤ h²`. For `θ ≥ 1/2` and `d ≥ 0`, every step
`τ ≥ 0` satisfies both conditions.

## Main results

* `TauCeti.norm_thetaStep_pow_le_one`: stability of the θ-method for the heat equation with
  Dirichlet boundary conditions.

## References

* W. Hundsdorfer and J. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003: (6.19), p. 104, and (6.20) and
  Table 6.1, p. 105.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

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
    rw [RCLike.re_to_real] at hT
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
