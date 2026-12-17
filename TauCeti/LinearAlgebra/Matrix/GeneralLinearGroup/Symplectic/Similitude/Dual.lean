/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Contragredients and scalar twists in the symplectic similitude group

Inverse transpose restricts to an involutive automorphism of `GSp`, and inverts the full
similitude multiplier. Scalar matrices form a central subgroup with multiplier `θ²`.
Consequently the twist `θ r⁻ᵀ` has multiplier `μ⁻¹ θ²`. Applied pointwise to a representation
and a unit-valued character, this computes the full multiplier of its twisted contragredient.

The inverse-form identity `TauCeti.transpose_smul_transpose_inv_mul_inv_mul_eq_smul` is proved in
`TauCeti.LinearAlgebra.Matrix.Congruence`.
For the standard alternating form, its inverse is its negative, so the contragredient remains
in the same similitude group. The constructions here work in every characteristic and in rank zero.
The multiplier formulas require `l` to be nonempty.
-/

public section

open Matrix

namespace TauCeti.GSp

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- Inverse transpose preserves the symplectic similitude group. -/
theorem inverseTranspose_mem {M : GL (l ⊕ l) R} (hM : M ∈ GSp l R) :
    GeneralLinearGroup.inverseTranspose M ∈ GSp l R := by
  exact mem_iff'.2 (by
    simpa only [GeneralLinearGroup.coe_inverseTranspose, transpose_transpose] using
      mem_iff.1 ((GSp l R).inv_mem hM))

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

/-- The contragredient automorphism is its own inverse. -/
@[simp]
theorem inverseTranspose_symm :
    (inverseTranspose : GSp l R ≃* GSp l R).symm = inverseTranspose :=
  MulEquiv.ext fun M ↦ by rw [MulEquiv.symm_apply_eq, inverseTranspose_inverseTranspose]

/-- The contragredient inverts the full multiplier. -/
@[simp]
theorem multiplier_inverseTranspose [Nonempty l] (M : GSp l R) :
    multiplier l R (inverseTranspose M) = (multiplier l R M)⁻¹ := by
  rw [multiplier_eq_iff, coe_inverseTranspose,
    GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff]
  simpa only [GeneralLinearGroup.coe_inverseTranspose, transpose_transpose, map_inv,
    Subgroup.coe_inv] using mul_J_mul_transpose M⁻¹

/-- Inverse transpose inverts central scalar similitudes. -/
@[simp]
theorem inverseTranspose_scalar (θ : Rˣ) :
    inverseTranspose (scalar θ : GSp l R) = scalar θ⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  simp [GeneralLinearGroup.coe_inverseTranspose, ← map_inv,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

/-- The product homomorphism taking `(M, θ)` to the contragredient of `M` twisted by `θ`.
For a representation `ρ` and a character `θ`, compose this with `ρ.prod θ`. -/
def dualTwist : GSp l R × Rˣ →* GSp l R :=
  inverseTranspose.toMonoidHom.noncommCoprod scalar fun M θ =>
    (scalar_commute θ (inverseTranspose M)).symm

/-- The twisted contragredient is the product of inverse transpose and the scalar matrix. -/
theorem dualTwist_apply (M : GSp l R) (θ : Rˣ) :
    dualTwist (M, θ) = inverseTranspose M * scalar θ :=
  MonoidHom.noncommCoprod_apply ..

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

end TauCeti.GSp
