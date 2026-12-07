/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Similitude.Dual

/-!
# Contragredients and scalar twists in the symplectic similitude group

Inverse transpose restricts to an involutive automorphism of `GSp`, and inverts the full
similitude multiplier. Scalar matrices form a central subgroup with multiplier `θ²`.
Consequently the twist `θ r⁻ᵀ` has multiplier `μ⁻¹ θ²`. Applied pointwise to a representation
and a unit-valued character, this computes the full multiplier of its twisted contragredient.
In particular, a cyclotomic twist by `ε⁻³` gives the multiplier `μ⁻¹ ε⁻⁶`.

The general inverse-form identity is in `TauCeti.LinearAlgebra.Matrix.Similitude.Dual`.
For the standard alternating form, its inverse is its negative, so the contragredient remains
in the same similitude group. The constructions here work in every characteristic.
-/

public section

open Matrix

namespace TauCeti.GSp

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- Inverse transpose preserves the symplectic similitude group. -/
theorem inverseTranspose_mem {M : GL (l ⊕ l) R} (hM : M ∈ GSp l R) :
    GeneralLinearGroup.inverseTranspose M ∈ GSp l R := by
  obtain ⟨μ, hμ⟩ := mem_iff'.1 hM
  refine mem_iff'.2 ⟨μ⁻¹, ?_⟩
  have h := Matrix.inv_mul_inv_mul_transpose_eq_inv_smul hμ
  simpa only [GeneralLinearGroup.coe_inverseTranspose, transpose_transpose,
    GeneralLinearGroup.coe_inv, J_inv, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
    neg_inj] using h

/-- The contragredient automorphism of the symplectic similitude group. -/
def inverseTranspose : GSp l R ≃* GSp l R where
  toFun M := ⟨GeneralLinearGroup.inverseTranspose M.val, inverseTranspose_mem M.property⟩
  invFun M := ⟨GeneralLinearGroup.inverseTranspose M.val, inverseTranspose_mem M.property⟩
  left_inv M := Subtype.ext (GeneralLinearGroup.inverseTranspose_inverseTranspose M.val)
  right_inv M := Subtype.ext (GeneralLinearGroup.inverseTranspose_inverseTranspose M.val)
  map_mul' M N := Subtype.ext (map_mul GeneralLinearGroup.inverseTranspose M.val N.val)

/-- The underlying general linear matrix of the contragredient. -/
@[simp]
theorem coe_inverseTranspose (M : GSp l R) :
    (inverseTranspose M : GL (l ⊕ l) R) = GeneralLinearGroup.inverseTranspose M.val :=
  (rfl)

/-- Taking the contragredient twice recovers the original similitude. -/
@[simp]
theorem inverseTranspose_inverseTranspose (M : GSp l R) :
    inverseTranspose (inverseTranspose M) = M := by
  apply Subtype.ext
  simp

/-- The contragredient inverts the full multiplier. -/
@[simp]
theorem multiplier_inverseTranspose [Nonempty l] (M : GSp l R) :
    multiplier l R (inverseTranspose M) = (multiplier l R M)⁻¹ := by
  apply multiplier_eq_iff.2
  rw [coe_inverseTranspose, GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff]
  have h := Matrix.inv_mul_inv_mul_transpose_eq_inv_smul (transpose_mul_J_mul M)
  simpa only [GeneralLinearGroup.coe_inverseTranspose, transpose_transpose,
    GeneralLinearGroup.coe_inv, J_inv, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
    neg_inj] using h

/-- A scalar matrix is a symplectic similitude. -/
theorem scalar_mem (θ : Rˣ) : GeneralLinearGroup.scalar (l ⊕ l) θ ∈ GSp l R := by
  refine mem_iff.2 ⟨θ ^ 2, ?_⟩
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    smul_smul, pow_two]

/-- The central scalar homomorphism into the symplectic similitude group. -/
def scalar : Rˣ →* GSp l R :=
  (GeneralLinearGroup.scalar (l ⊕ l)).codRestrict (GSp l R) scalar_mem

/-- The scalar homomorphism has the usual scalar matrix as its underlying value. -/
@[simp]
theorem coe_scalar (θ : Rˣ) :
    ((scalar θ : GSp l R) : GL (l ⊕ l) R) = GeneralLinearGroup.scalar (l ⊕ l) θ :=
  (rfl)

/-- Scalar similitudes are central. -/
theorem scalar_commute (θ : Rˣ) (M : GSp l R) : scalar θ * M = M * scalar θ :=
  Subtype.ext (GeneralLinearGroup.scalar_commute θ M.val)

/-- The multiplier of a scalar matrix is its scalar squared. -/
@[simp]
theorem multiplier_scalar [Nonempty l] (θ : Rˣ) :
    multiplier l R (scalar θ : GSp l R) = θ ^ 2 := by
  apply multiplier_eq_iff.2
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    smul_smul, pow_two]

/-- The product homomorphism taking `(M, θ)` to the contragredient of `M` twisted by `θ`.
For a representation `ρ` and a character `θ`, compose this with `ρ.prod θ`. -/
def dualTwist : GSp l R × Rˣ →* GSp l R :=
  inverseTranspose.toMonoidHom.noncommCoprod scalar fun M θ =>
    (scalar_commute θ (inverseTranspose M)).symm

/-- The twisted contragredient is the product of inverse transpose and the scalar matrix. -/
theorem dualTwist_apply (M : GSp l R) (θ : Rˣ) :
    dualTwist (M, θ) = inverseTranspose M * scalar θ :=
  (rfl)

/-- The underlying matrix of the twisted contragredient is `θ` times inverse transpose. -/
@[simp]
theorem coe_dualTwist (M : GSp l R) (θ : Rˣ) :
    (((dualTwist (M, θ) : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      (θ : R) • ((M.val⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ := by
  simp [dualTwist_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal]

/-- The twisted contragredient has full multiplier `μ⁻¹ θ²`. -/
@[simp]
theorem multiplier_dualTwist [Nonempty l] (M : GSp l R) (θ : Rˣ) :
    multiplier l R (dualTwist (M, θ)) = (multiplier l R M)⁻¹ * θ ^ 2 := by
  simp [dualTwist_apply]

-- The good-prime normalization keeps the central unit, rather than only its square.
example [Nonempty l] (q T₀ : Rˣ) (M : GSp l R)
    (hM : multiplier l R M = q ^ 3 * T₀) :
    multiplier l R (dualTwist (M, q ^ 3)) = q ^ 3 * T₀⁻¹ := by
  rw [multiplier_dualTwist, hM]
  group
  exact mul_comm _ _

-- The matrix diag(2, 3) is the scalar 2 times diag(1, 3/2).
example :
    (multiplier (Fin 1) ℚ (dualTwist
      (scalar (Units.mk0 2 (by norm_num)) *
        siegelCocharacter (Fin 1) ℚ (Units.mk0 (3 / 2) (by norm_num)),
        Units.mk0 5 (by norm_num))) : ℚ) = 25 / 6 := by
  norm_num

-- Equal determinants do not recover the full multiplier, even over ℤ/4.
example :
    multiplier (Fin 2) (ZMod 4) (siegelCocharacter (Fin 2) (ZMod 4) 1) ≠
        multiplier (Fin 2) (ZMod 4) (siegelCocharacter (Fin 2) (ZMod 4) (-1)) ∧
      (((siegelCocharacter (Fin 2) (ZMod 4) 1 : GSp (Fin 2) (ZMod 4)) :
        GL (Fin 2 ⊕ Fin 2) (ZMod 4)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 4)).det =
      (((siegelCocharacter (Fin 2) (ZMod 4) (-1) : GSp (Fin 2) (ZMod 4)) :
        GL (Fin 2 ⊕ Fin 2) (ZMod 4)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 4)).det := by
  constructor
  · simp only [multiplier_siegelCocharacter]
    decide
  · rw [det_siegelCocharacter, det_siegelCocharacter]
    norm_num

end TauCeti.GSp
