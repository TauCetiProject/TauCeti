/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.Abelianization

/-!
# Determinant characters of modular-group representations

The native abelianization kills every determinant character after the twelfth power.
-/

public noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

open Matrix
open scoped MatrixGroups

namespace MonoidHom

/-- The determinant character induced by an actual finite-dimensional representation. -/
def determinantCharacter (ρ : SL(2, ℤ) →* GL ι R) : SL(2, ℤ) →* Rˣ :=
  Matrix.GeneralLinearGroup.det.comp ρ

/-- Evaluating the determinant character gives the determinant of the representation matrix. -/
@[simp] theorem determinantCharacter_apply (ρ : SL(2, ℤ) →* GL ι R)
    (γ : SL(2, ℤ)) :
    ((determinantCharacter ρ γ : Rˣ) : R) =
      Matrix.det (ρ γ : Matrix ι ι R) := by
  exact Matrix.GeneralLinearGroup.val_det_apply (ρ γ)

/-- Every value of the actual determinant character has order dividing twelve. -/
theorem determinantCharacter_pow_twelve_eq_one
    (ρ : SL(2, ℤ) →* GL ι R) (γ : SL(2, ℤ)) :
    determinantCharacter ρ γ ^ 12 = 1 :=
  TauCeti.ModularGroup.apply_pow_twelve_eq_one (determinantCharacter ρ) γ

/-- Scalar form of character killing, ready for the twelfth power of the actual Wronskian. -/
theorem determinant_pow_twelve_eq_one
    (ρ : SL(2, ℤ) →* GL ι R) (γ : SL(2, ℤ)) :
    Matrix.det (ρ γ : Matrix ι ι R) ^ 12 = 1 := by
  have h := congrArg (fun u : Rˣ => (u : R))
    (determinantCharacter_pow_twelve_eq_one ρ γ)
  simpa using h

end MonoidHom
