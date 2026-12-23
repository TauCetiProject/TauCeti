/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.Abelianization
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Determinant characters of modular-group representations

The native abelianization kills every determinant character after the twelfth power.
-/

public noncomputable section

open Matrix
open scoped MatrixGroups

namespace TauCeti.ModularGroup

/-- The determinant character induced by an actual finite-dimensional representation. -/
def determinantCharacter {r : ℕ} (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) : SL(2, ℤ) →* ℂˣ :=
  Matrix.GeneralLinearGroup.det.comp ρ

/-- Evaluating the determinant character gives the determinant of the representation matrix. -/
@[simp] theorem determinantCharacter_apply {r : ℕ} (ρ : SL(2, ℤ) →* GL (Fin r) ℂ)
    (γ : SL(2, ℤ)) :
    ((determinantCharacter ρ γ : ℂˣ) : ℂ) =
      Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ) := by
  exact Matrix.GeneralLinearGroup.val_det_apply (ρ γ)

/-- Every value of the actual determinant character has order dividing twelve. -/
theorem determinantCharacter_pow_twelve_eq_one {r : ℕ}
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (γ : SL(2, ℤ)) :
    determinantCharacter ρ γ ^ 12 = 1 :=
  ModularGroup.apply_pow_twelve_eq_one (determinantCharacter ρ) γ

/-- Scalar form of character killing, ready for the twelfth power of the actual Wronskian. -/
theorem determinant_pow_twelve_eq_one {r : ℕ}
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (γ : SL(2, ℤ)) :
    Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ) ^ 12 = 1 := by
  have h := congrArg (fun u : ℂˣ => (u : ℂ))
    (determinantCharacter_pow_twelve_eq_one ρ γ)
  simpa using h

end TauCeti.ModularGroup
