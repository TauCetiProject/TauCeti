/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Gram matrices of forms with a twisted invariance

Let `K` be a commutative semiring and `B` a bilinear form on `ι → K` with Gram matrix `P`. For
matrices `M`, `X` and a scalar `a`, `B (M v₁) (X v₂) = a B v₁ v₂` for all `v₁`, `v₂` exactly when
`ᵀM P X = a P`. When `M` and `P` are invertible, this says that `P⁻¹` conjugates `X` to
`a • ᵀ(M⁻¹)`: `X P⁻¹ = P⁻¹ (a • ᵀ(M⁻¹))`. For `M = R(g)` and `X = R(g^c)`, for a representation `R`
and an automorphism `g ↦ g^c`, a pairing with this invariance conjugates `g ↦ R(g^c)` to a twist of
the contragredient of `R`.

## Main results

* `LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff`: `B (M v₁) (X v₂) = a B v₁ v₂`
  for all `v₁`, `v₂` exactly when `ᵀM P X = a P` for the Gram matrix `P` of `B`.
* `Matrix.GeneralLinearGroup.transpose_mul_mul_eq_smul_iff`: for `M`, `P ∈ GL_ι(K)`,
  `ᵀM P X = a P` exactly when `X P⁻¹ = P⁻¹ (a • ᵀ(M⁻¹))`.
-/

public section

open Matrix

variable {K ι : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι]

namespace LinearMap.BilinForm

/-- **The Gram matrix of a form with a twisted invariance.** A bilinear form `B` on `ι → K`
satisfies `B (M v₁) (X v₂) = a B v₁ v₂` for all `v₁`, `v₂` exactly when its Gram matrix `P`
satisfies `ᵀM P X = a P`. -/
theorem transpose_mul_toMatrix'_mul_eq_smul_iff (B : LinearMap.BilinForm K (ι → K))
    (M X : Matrix ι ι K) (a : K) :
    Mᵀ * B.toMatrix' * X = a • B.toMatrix' ↔ ∀ v₁ v₂, B (M *ᵥ v₁) (X *ᵥ v₂) = a * B v₁ v₂ := by
  rw [mul_toMatrix'_mul, transpose_transpose, ← map_smul, toMatrix'.injective.eq_iff]
  constructor
  · intro h v₁ v₂
    simpa using LinearMap.congr_fun₂ h v₁ v₂
  · intro h
    refine LinearMap.ext₂ fun v₁ v₂ ↦ ?_
    simpa using h v₁ v₂

end LinearMap.BilinForm

namespace Matrix.GeneralLinearGroup

/-- **An invertible Gram matrix conjugates to a twisted contragredient.** For `M`, `P ∈ GL_ι(K)`,
a matrix `X` and a scalar `a`, `ᵀM P X = a P` exactly when `X P⁻¹ = P⁻¹ (a • ᵀ(M⁻¹))`. -/
theorem transpose_mul_mul_eq_smul_iff (M P : GL ι K) (X : Matrix ι ι K) (a : K) :
    (M : Matrix ι ι K)ᵀ * P * X = a • (P : Matrix ι ι K) ↔
      X * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
        ((P⁻¹ : GL ι K) : Matrix ι ι K) * (a • ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ) := by
  have hQT : ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * (M : Matrix ι ι K)ᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have hTQ : (M : Matrix ι ι K)ᵀ * ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  -- both sides say `P X = a • (ᵀ(M⁻¹) P)`
  have key : (M : Matrix ι ι K)ᵀ * P * X = a • (P : Matrix ι ι K) ↔
      (P : Matrix ι ι K) * X = a • (((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * P) := by
    constructor
    · intro h
      calc (P : Matrix ι ι K) * X =
            ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * ((M : Matrix ι ι K)ᵀ * P * X) := by
            rw [← mul_assoc, ← mul_assoc, hQT, one_mul]
        _ = a • (((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * P) := by rw [h, mul_smul_comm]
    · intro h
      rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, hTQ, one_mul]
  rw [key, Units.mul_inv_eq_iff_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, smul_mul_assoc]

end Matrix.GeneralLinearGroup
