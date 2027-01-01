/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Character
public import TauCeti.Algebra.Lie.BaseChange.Hom

/-!
# Extension of scalars of a character of a Lie algebra

Let `L` be a Lie algebra over a commutative ring `R` and let `A` be a commutative `R`-algebra. A
character `χ : L → R` extends to the character `a ⊗ x ↦ χ x • a` of the Lie algebra `A ⊗[R] L` over
`A`.

## Main definitions

* `LieAlgebra.LieCharacter.baseChange`: the extension of scalars of a character.

## Main results

* `LieAlgebra.LieCharacter.baseChange_rTensor`: naturality for `R`-linear maps of the coefficients.
-/

public section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- The extension of scalars of a character commutes with every `R`-linear map of the coefficients,
for instance with a derivation. -/
theorem baseChange_rTensor {B : Type*} [CommRing B] [Algebra R B] (χ : LieCharacter R L)
    (φ : A →ₗ[R] B) (β : A ⊗[R] L) :
    χ.baseChange B (φ.rTensor L β) = φ (χ.baseChange A β) := by
  induction β with
  | add β β' h h' => simp only [map_add, h, h']
  | tmul a x => simp

end LieAlgebra.LieCharacter
