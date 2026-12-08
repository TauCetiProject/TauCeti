/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Polynomial bounds on the exponential of a Hermitian matrix

A scalar inequality `f x ≤ g x` on the spectrum of a Hermitian matrix `A` transfers to
`f(A) ≤ g(A)` in the Loewner order. This file records such bounds on the matrix exponential
over `𝕜 = ℝ, ℂ`: the tangent bound `1 + A ≤ exp A`, and the quadratic majorant
`exp (θ A) ≤ 1 + θ A + (θ² / (2 (1 - θ b / 3))) A²` for a matrix with eigenvalues at most `b`,
which is the matrix form of Bernstein's bound on the exponential and the first step of the matrix
Bernstein inequality.

## Main results

* `Matrix.IsHermitian.one_add_le_exp`: `1 + A ≤ exp A`.
* `Matrix.IsHermitian.exp_smul_le_one_add_smul_add_smul_sq`: the quadratic majorant of
  `exp (θ A)`.
* `Matrix.IsHermitian.norm_exp_le`: `‖exp A‖ ≤ e^r` when the eigenvalues of `A` are at most `r`.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Lemma 6.7.
-/

public section

open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a Hermitian matrix `A`, `1 + A ≤ exp A` in the Loewner order: the transfer of
`1 + x ≤ e^x`. -/
theorem IsHermitian.one_add_le_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    1 + A ≤ NormedSpace.exp A := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have h : 1 + A = cfc (fun x : ℝ ↦ 1 + x) A := by
    rw [cfc_const_add 1 (fun x : ℝ ↦ x) A, cfc_id' ℝ A, map_one]
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, h]
  exact cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]

/-- **The Bernstein bound on the matrix exponential** (Tropp 2012, Lemma 6.7). If every
eigenvalue of the Hermitian matrix `A` is at most `b`, with `0 ≤ b`, `0 ≤ θ` and `θ * b < 3`, then
`exp (θ A) ≤ 1 + θ A + (θ² / (2 (1 - θ b / 3))) A²` in the Loewner order. This is the transfer of
the scalar bound `Real.exp_mul_le_one_add_mul_add_mul_sq_of_le`. -/
theorem IsHermitian.exp_smul_le_one_add_smul_add_smul_sq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {b θ : ℝ} (hAb : ∀ x ∈ spectrum ℝ A, x ≤ b) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    NormedSpace.exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • (A * A) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have h1 : NormedSpace.exp (θ • A) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) A := by
    rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all θ).smul hsa),
      ← cfc_comp_smul θ Real.exp A]
    rfl
  have h2 : 1 + θ • A + (θ ^ 2 / (2 * (1 - θ * b / 3))) • (A * A) =
      cfc (fun x : ℝ ↦ 1 + θ * x + θ ^ 2 / (2 * (1 - θ * b / 3)) * x ^ 2) A := by
    rw [cfc_add A (fun x : ℝ ↦ 1 + θ * x) fun x ↦ θ ^ 2 / (2 * (1 - θ * b / 3)) * x ^ 2,
      cfc_const_add 1 (fun x : ℝ ↦ θ * x) A, cfc_const_mul_id θ A,
      cfc_const_mul _ (fun x : ℝ ↦ x ^ 2) A, cfc_pow_id A 2, map_one, pow_two A]
  rw [h1, h2]
  exact cfc_mono fun x hx ↦ Real.exp_mul_le_one_add_mul_add_mul_sq_of_le (hAb x hx) hb hθ hθb

/-- If every eigenvalue of the Hermitian matrix `A` is at most `r`, then `‖exp A‖ ≤ e^r` in the
Euclidean operator norm. -/
theorem IsHermitian.norm_exp_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) {r : ℝ}
    (hr : ∀ x ∈ spectrum ℝ A, x ≤ r) : ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsp : spectrum ℝ (NormedSpace.exp A) = Real.exp '' spectrum ℝ A := by
    rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, cfc_map_spectrum Real.exp A]
  rw [hA.exp.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg (Real.exp_pos r).le]
  intro i
  obtain ⟨x, hx, hxi⟩ := hsp.subset
    (hA.exp.spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self i)
  rw [← hxi, Real.norm_of_nonneg (Real.exp_pos x).le]
  exact Real.exp_le_exp.2 (hr x hx)

end Matrix
