/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.Matrix.SkewAdjoint

/-!
# Matrix exponential lines preserving a bilinear form

For a square matrix `J` over a complete normed commutative `ℝ`-algebra `𝕜`, a matrix `A` generates
a real one-parameter exponential family `t ↦ exp (t • A)` preserving `J` in the sense
`(exp (t • A))ᵀ * J * exp (t • A) = J` if and only if `A` belongs to
`skewAdjointMatricesLieSubalgebra J` (`Aᵀ * J = J * (-A)`). Neither invertibility nor symmetry of
`J` is required: skew-adjointness gives `SemiconjBy J A (-Aᵀ)`, whose exponential identity
yields `J`-invariance immediately, while the converse differentiates at `t = 0`.

When `J.det` is a non-zerodivisor in `𝕜`, applying `J`-invariance to `(1 / 2 : ℝ) • A` makes
`Matrix.toLin' (exp ((1 / 2 : ℝ) • A))` an isometry of `Matrix.toLinearMap₂' 𝕜 J`, so
`TauCeti.BilinForm.IsIsometry.det_sq_eq_one` gives `(exp ((1 / 2 : ℝ) • A)).det ^ 2 = 1`, and
exponential doubling (`exp A = exp ((1 / 2 : ℝ) • A) ^ 2`) forces `(exp A).det = 1`.

## Main results

* `Matrix.exp_transpose_mul_mul_exp_of_mem_skewAdjointMatricesLieSubalgebra`: `J`-skew-adjoint
  matrices exponentiate to `J`-preserving matrices, for arbitrary `J`.
* `Matrix.forall_exp_smul_transpose_mul_mul_eq_iff_mem_skewAdjointMatricesLieSubalgebra`: the real
  exponential line of `A` preserves `J` if and only if `A ∈ skewAdjointMatricesLieSubalgebra J`.
* `Matrix.det_exp_eq_one_of_mem_skewAdjointMatricesLieSubalgebra`: when `J.det ∈ nonZeroDivisors 𝕜`,
  the exponential of `A ∈ skewAdjointMatricesLieSubalgebra J` has determinant `1`.
-/

public section

open NormedSpace
open scoped Matrix Matrix.Norms.Operator nonZeroDivisors

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance] NormedAlgebra.toNormedSpace

/-- The matrix exponential of an element of `skewAdjointMatricesLieSubalgebra J` preserves `J`,
without any invertibility or symmetry assumption on `J`. -/
theorem exp_transpose_mul_mul_exp_of_mem_skewAdjointMatricesLieSubalgebra
    (J A : Matrix n n 𝕜) (hA : A ∈ skewAdjointMatricesLieSubalgebra J) :
    (exp A)ᵀ * J * exp A = J := by
  have hsemi : SemiconjBy J A (-Aᵀ) := by
    rw [mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule_iff_skewAdjointDefect,
      skewAdjointDefect_apply] at hA
    rw [SemiconjBy, neg_mul]
    exact eq_neg_of_add_eq_zero_right hA
  have h := hsemi.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg] at h
  have ht : exp Aᵀ = (exp A)ᵀ := Matrix.exp_transpose A
  rwa [ht] at h

/-- A matrix `A` generates a `J`-preserving real exponential line if and only if `A` belongs to
`skewAdjointMatricesLieSubalgebra J`. -/
@[simp]
theorem forall_exp_smul_transpose_mul_mul_eq_iff_mem_skewAdjointMatricesLieSubalgebra
    (J A : Matrix n n 𝕜) :
    (∀ t : ℝ, (exp (t • A))ᵀ * J * exp (t • A) = J) ↔
      A ∈ skewAdjointMatricesLieSubalgebra J := by
  constructor
  · intro h
    -- `hasDerivAt_const` synthesizes the operator-normed group/topology while
    -- `hasDerivAt_exp_smul_transpose_mul_mul_exp_smul` uses `Matrix`'s default instances; `exact`
    -- via `congr_of_eventuallyEq` bridges those definitionally equal instances directly.
    have hconst : HasDerivAt (fun s : ℝ ↦ (exp (s • A))ᵀ * J * exp (s • A)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) J).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
    have hderiv : HasDerivAt (fun s : ℝ ↦ (exp (s • A))ᵀ * J * exp (s • A))
        (exp ((0 : ℝ) • Aᵀ) * (Aᵀ * J + J * A) * exp ((0 : ℝ) • A)) 0 :=
      hasDerivAt_exp_smul_transpose_mul_mul_exp_smul J A (0 : ℝ)
    have h0 := hderiv.unique hconst
    simp only [zero_smul, exp_zero, one_mul, mul_one] at h0
    rw [mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule_iff_skewAdjointDefect,
      skewAdjointDefect_apply]
    exact h0
  · intro hA t
    exact exp_transpose_mul_mul_exp_of_mem_skewAdjointMatricesLieSubalgebra J (t • A)
      (((skewAdjointMatricesLieSubalgebra J).toSubmodule.restrictScalars ℝ).smul_mem t hA)

/-- When `J.det` is a non-zerodivisor in `𝕜`, the exponential of every
`A ∈ skewAdjointMatricesLieSubalgebra J` has determinant `1`. -/
theorem det_exp_eq_one_of_mem_skewAdjointMatricesLieSubalgebra
    {J : Matrix n n 𝕜} (hJ : J.det ∈ 𝕜⁰) (A : Matrix n n 𝕜)
    (hA : A ∈ skewAdjointMatricesLieSubalgebra J) :
    (exp A).det = 1 := by
  have hsq : (exp ((1 / 2 : ℝ) • A)).det ^ 2 = 1 := by
    let B : LinearMap.BilinForm 𝕜 (n → 𝕜) := Matrix.toLinearMap₂' 𝕜 J
    let f : (n → 𝕜) →ₗ[𝕜] (n → 𝕜) := Matrix.toLin' (exp ((1 / 2 : ℝ) • A))
    have hf : TauCeti.BilinForm.IsIsometry B f := by
      rw [TauCeti.BilinForm.isIsometry_iff_toMatrix (Pi.basisFun 𝕜 n)]
      simpa only [B, f, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
        LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix',
        LinearMap.toMatrix'_toLinearMap₂'] using
        (forall_exp_smul_transpose_mul_mul_eq_iff_mem_skewAdjointMatricesLieSubalgebra J A).mpr
          hA (1 / 2 : ℝ)
    have hG : (LinearMap.BilinForm.toMatrix (Pi.basisFun 𝕜 n) B).det ∈ 𝕜⁰ := by
      simpa only [B, LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix',
        LinearMap.toMatrix'_toLinearMap₂'] using hJ
    simpa only [f, ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin'] using
      hf.det_sq_eq_one (Pi.basisFun 𝕜 n) hG
  have hdouble : exp A = exp ((1 / 2 : ℝ) • A) ^ 2 := by
    rw [pow_two]
    exact Matrix.exp_eq_mul_exp_half A
  rw [hdouble, Matrix.det_pow, hsq]

end Matrix
