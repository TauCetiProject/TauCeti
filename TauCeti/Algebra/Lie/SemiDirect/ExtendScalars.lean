/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.RingTheory.Derivation.Lie

/-!
# Coefficient derivations acting on extended modules

Let `L` be a Lie algebra over a commutative ring `R` and let `A` be a commutative `R`-algebra. The
derivations of `A` act on `A ⊗[R] L` through the coefficients (Mathlib's
`Lie.Derivation.ofDerivation`), so there is a semidirect sum
`(A ⊗[R] L) ⋊⁅Lie.Derivation.ofDerivation L⁆ Derivation R A A`. This file lets it act by first-order
differential operators:

* on `A ⊗[R] M`, for a Lie module `M` of `L`: the pair `(β, D)` acts by `D ⊗ 1` plus the action of
  `β`;
* on `A`, for a character `χ` of `L`: the pair `(β, D)` acts by `f ↦ χ_A(β) f + D f`, where
  `χ_A : A ⊗[R] L → A` is the `A`-linear extension of `χ`.

## Main definitions

* `Lie.Derivation.extendScalarsRep`: the action on `A ⊗[R] M`.
* `LieAlgebra.LieCharacter.baseChange`: the extension of scalars of a character.
* `LieAlgebra.LieCharacter.extendScalarsRep`: the action on `A` twisted by a character.
-/

public section

open scoped TensorProduct
open LieAlgebra (SemiDirectSum LieCharacter)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Lie.Derivation

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The Leibniz rule for a derivation of the coefficients and the action of `A ⊗[R] L` on
`A ⊗[R] M`. -/
theorem _root_.Derivation.rTensor_lie (D : Derivation R A A) (β : A ⊗[R] L) (m : A ⊗[R] M) :
    (D : A →ₗ[R] A).rTensor M ⁅β, m⁆ =
      ⁅(D : A →ₗ[R] A).rTensor L β, m⁆ + ⁅β, (D : A →ₗ[R] A).rTensor M m⁆ := by
  induction β with
  | add β β' h h' => rw [add_lie β β' m, map_add, h, h', map_add, add_lie, add_lie]; abel
  | tmul a x =>
    induction m with
    | add m m' h h' => rw [lie_add _ m m', map_add, h, h', map_add, lie_add, lie_add]; abel
    | tmul b v =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
      rw [add_comm, mul_comm b]

variable (R A L M) in
/-- The Lie algebra `A ⊗[R] L` acting on `A ⊗[R] M`, over the base ring `R`. -/
private noncomputable def extendScalarsToEnd : A ⊗[R] L →ₗ⁅R⁆ Module.End R (A ⊗[R] M) where
  toFun β := (LieModule.toEnd A (A ⊗[R] L) (A ⊗[R] M) β).restrictScalars R
  map_add' β γ := by ext; simp
  map_smul' r β := by
    rw [algebra_compatible_smul A r β, map_smul]
    ext
    simp
  map_lie' {β γ} := LinearMap.ext fun m ↦ by simp [Ring.lie_def]

private theorem extendScalarsToEnd_apply (β : A ⊗[R] L) (m : A ⊗[R] M) :
    extendScalarsToEnd R A L M β m = ⁅β, m⁆ :=
  rfl

variable (R A M) in
/-- The derivations of `A` acting on `A ⊗[R] M` through the coefficients. -/
private noncomputable def rTensorHom : Derivation R A A →ₗ⁅R⁆ Module.End R (A ⊗[R] M) where
  toFun D := (D : A →ₗ[R] A).rTensor M
  map_add' D E := LinearMap.rTensor_add ..
  map_smul' r D := LinearMap.rTensor_smul ..
  map_lie' {D E} := by
    ext a m
    simp [Ring.lie_def]

private theorem rTensorHom_apply (D : Derivation R A A) :
    rTensorHom R A M D = (D : A →ₗ[R] A).rTensor M :=
  rfl

variable (R A L M) in
/-- The action of the derivations of `A` and of `A ⊗[R] L` on `A ⊗[R] M`, for a Lie module `M` of
`L`: the pair `(β, D)` acts by `m ↦ ⁅β, m⁆ + (D ⊗ 1) m`. -/
noncomputable def extendScalarsRep :
    ((A ⊗[R] L) ⋊⁅ofDerivation L⁆ Derivation R A A) →ₗ⁅R⁆ Module.End R (A ⊗[R] M) :=
  SemiDirectSum.lift (extendScalarsToEnd R A L M) (rTensorHom R A M) fun D β ↦
    LinearMap.ext fun m ↦ by
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, rTensorHom_apply,
        extendScalarsToEnd_apply, _root_.Derivation.rTensor_lie, ofDerivation_apply,
        add_sub_cancel_right]

@[simp]
theorem extendScalarsRep_apply (z : (A ⊗[R] L) ⋊⁅ofDerivation L⁆ Derivation R A A)
    (m : A ⊗[R] M) :
    extendScalarsRep R A L M z m = ⁅z.left, m⁆ + (z.right : A →ₗ[R] A).rTensor M m := by
  rw [extendScalarsRep, SemiDirectSum.lift_apply, LinearMap.add_apply, extendScalarsToEnd_apply,
    rTensorHom_apply]

end Module

end Lie.Derivation

namespace LieAlgebra.LieCharacter

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

variable (A) in
/-- The `A`-linear extension `A ⊗[R] L → A` of a character of `L`, `a ⊗ x ↦ χ x • a`. -/
noncomputable def baseChange (χ : LieCharacter R L) : LieCharacter A (A ⊗[R] L) :=
  ((Algebra.ofId R A : R →ₗ⁅R⁆ A).comp χ).liftBaseChange A

@[simp]
theorem baseChange_tmul (χ : LieCharacter R L) (a : A) (x : L) :
    χ.baseChange A (a ⊗ₜ x) = χ x • a := by
  simp [baseChange, Algebra.ofId_apply, Algebra.smul_def, mul_comm]

/-- The extension of a character commutes with the derivations of the coefficients. -/
theorem baseChange_rTensor (χ : LieCharacter R L) (D : Derivation R A A)
    (β : A ⊗[R] L) :
    χ.baseChange A ((D : A →ₗ[R] A).rTensor L β) = D (χ.baseChange A β) := by
  induction β with
  | add β β' h h' => simp only [map_add, h, h']
  | tmul a x => simp

/-- Multiplication by the values of the extension of a character. -/
private noncomputable def toEnd (χ : LieCharacter R L) :
    A ⊗[R] L →ₗ⁅R⁆ Module.End R A where
  toFun β := LinearMap.mulLeft R (χ.baseChange A β)
  map_add' β γ := by ext; simp [add_mul]
  map_smul' r β := by
    rw [algebra_compatible_smul A r β, map_smul]
    ext
    simp [Algebra.smul_def]
  map_lie' {β γ} := by
    ext f
    simp [Ring.lie_def, mul_left_comm, mul_comm]

private theorem toEnd_apply (χ : LieCharacter R L) (β : A ⊗[R] L) (f : A) :
    toEnd χ β f = χ.baseChange A β * f :=
  rfl

/-- The action of the derivations of `A` and of `A ⊗[R] L` on `A` twisted by a character `χ` of `L`:
the pair `(β, D)` acts by the first-order differential operator `f ↦ χ_A(β) f + D f`. -/
noncomputable def extendScalarsRep (χ : LieCharacter R L) :
    ((A ⊗[R] L) ⋊⁅Lie.Derivation.ofDerivation L⁆ Derivation R A A) →ₗ⁅R⁆ Module.End R A :=
  SemiDirectSum.lift (toEnd χ) (Derivation.toLinearMapLieHom R A) fun D β ↦
    LinearMap.ext fun f ↦ by
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
        Derivation.toLinearMapLieHom_apply, toEnd_apply, Derivation.coeFn_coe, Derivation.leibniz,
        Lie.Derivation.ofDerivation_apply, baseChange_rTensor, smul_eq_mul]
      ring

@[simp]
theorem extendScalarsRep_apply (χ : LieCharacter R L)
    (z : (A ⊗[R] L) ⋊⁅Lie.Derivation.ofDerivation L⁆ Derivation R A A) (f : A) :
    χ.extendScalarsRep z f = χ.baseChange A z.left * f + z.right f := by
  rw [extendScalarsRep, SemiDirectSum.lift_apply, LinearMap.add_apply, toEnd_apply,
    Derivation.toLinearMapLieHom_apply, Derivation.coeFn_coe]

end LieAlgebra.LieCharacter
