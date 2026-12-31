/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.BaseChange.Character
public import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.RingTheory.Derivation.BaseChange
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
* `LieAlgebra.LieCharacter.extendScalarsRep`: the action on `A` twisted by a character.

## Main results

* `Lie.Derivation.extendScalarsRep_smul`: the operators on `A ⊗[R] M` are first-order.
-/

public section

open scoped TensorProduct
open LieAlgebra (SemiDirectSum LieCharacter)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Lie.Derivation

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

variable (R A L M) in
/-- The action of the derivations of `A` and of `A ⊗[R] L` on `A ⊗[R] M`, for a Lie module `M` of
`L`: the pair `(β, D)` acts by `m ↦ ⁅β, m⁆ + (D ⊗ 1) m`. -/
noncomputable def extendScalarsRep :
    ((A ⊗[R] L) ⋊⁅ofDerivation L⁆ Derivation R A A) →ₗ⁅R⁆ Module.End R (A ⊗[R] M) :=
  -- Mathlib's `LieModule` structure on `A ⊗[R] M` is over `A`.
  have : LieModule R (A ⊗[R] L) (A ⊗[R] M) := .restrictScalars R A _ _
  SemiDirectSum.lift (LieModule.toEnd R (A ⊗[R] L) (A ⊗[R] M))
    (((Module.End.rTensorAlgHom R A M : Module.End R A →ₐ[R] _) :
      Module.End R A →ₗ⁅R⁆ Module.End R (A ⊗[R] M)).comp (Derivation.toLinearMapLieHom R A))
    fun D β ↦ LinearMap.ext fun m ↦ by
      simp [Ring.lie_def, _root_.Derivation.toLinearMap_rTensor_lie,
        -Module.End.rTensorAlgHom_apply_apply]

@[simp]
theorem extendScalarsRep_apply (z : (A ⊗[R] L) ⋊⁅ofDerivation L⁆ Derivation R A A)
    (m : A ⊗[R] M) :
    extendScalarsRep R A L M z m = ⁅z.left, m⁆ + (z.right : A →ₗ[R] A).rTensor M m := by
  simp [extendScalarsRep, -Module.End.rTensorAlgHom_apply_apply]

/-- The operator of `(β, D)` on `A ⊗[R] M` is first-order: it satisfies the Leibniz rule along `D`
for scalars in `A`. -/
theorem extendScalarsRep_smul (z : (A ⊗[R] L) ⋊⁅ofDerivation L⁆ Derivation R A A) (a : A)
    (m : A ⊗[R] M) :
    extendScalarsRep R A L M z (a • m) = a • extendScalarsRep R A L M z m + z.right a • m := by
  rw [extendScalarsRep_apply, extendScalarsRep_apply, _root_.Derivation.toLinearMap_rTensor_smul,
    lie_smul a z.left m, smul_add, add_assoc]

end Module

end Lie.Derivation

namespace LieAlgebra.LieCharacter

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

/-- The action of the derivations of `A` and of `A ⊗[R] L` on `A` twisted by a character `χ` of `L`:
the pair `(β, D)` acts by the first-order differential operator `f ↦ χ_A(β) f + D f`. -/
noncomputable def extendScalarsRep (χ : LieCharacter R L) :
    ((A ⊗[R] L) ⋊⁅Lie.Derivation.ofDerivation L⁆ Derivation R A A) →ₗ⁅R⁆ Module.End R A :=
  SemiDirectSum.lift ((χ.baseChange A).restrictScalars R).leftRegularRep
    (Derivation.toLinearMapLieHom R A) fun D β ↦ LinearMap.ext fun f ↦ by
      simp [Ring.lie_def, baseChange_rTensor, mul_comm f]

@[simp]
theorem extendScalarsRep_apply (χ : LieCharacter R L)
    (z : (A ⊗[R] L) ⋊⁅Lie.Derivation.ofDerivation L⁆ Derivation R A A) (f : A) :
    χ.extendScalarsRep z f = χ.baseChange A z.left * f + z.right f := by
  simp [extendScalarsRep]

end LieAlgebra.LieCharacter
