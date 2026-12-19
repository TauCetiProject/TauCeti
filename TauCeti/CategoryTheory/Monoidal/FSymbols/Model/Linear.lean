/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linearity of the monoidal F-symbol model

The tensor product is additive and linear in both variables over a commutative ring.
This completes the linear part of the model's monoidal structure independently of choosing
dual labels, evaluation maps, or a rigid structure.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped MonoidalCategory Kronecker

namespace TauCeti.FSymbols.Model

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R]
  {N : FusionRules ι} {P : FSymbols R N}

/-- Tensoring in the matrix model is additive in both variables. -/
instance instMonoidalPreadditive : MonoidalPreadditive (Model P.toPreFSymbols) where
  whiskerLeft_zero := by
    intro X Y Z
    funext c
    simp [whiskerLeft_apply, zero_apply, ← Pi.zero_def, blockDiagonal'_zero]
  zero_whiskerRight := by
    intro X Y Z
    funext c
    simp [whiskerRight_apply, zero_apply, ← Pi.zero_def, blockDiagonal'_zero]
  whiskerLeft_add := by
    intro X Y Z f g
    funext c
    simp only [whiskerLeft_apply, add_apply, add_kronecker, kronecker_add,
      ← Pi.add_def, blockDiagonal'_add]
  add_whiskerRight := by
    intro X Y Z f g
    funext c
    simp only [whiskerRight_apply, add_apply, add_kronecker, ← Pi.add_def,
      blockDiagonal'_add]

/-- Tensoring in the matrix model is R-linear in both variables. -/
instance instMonoidalLinear : MonoidalLinear R (Model P.toPreFSymbols) where
  whiskerLeft_smul := by
    intro X Y Z r f
    funext c
    simp only [whiskerLeft_apply, smul_apply, smul_kronecker, kronecker_smul,
      ← Pi.smul_def, blockDiagonal'_smul]
  smul_whiskerRight := by
    intro r X Y f Z
    funext c
    simp only [whiskerRight_apply, smul_apply, smul_kronecker, ← Pi.smul_def,
      blockDiagonal'_smul]

end TauCeti.FSymbols.Model
