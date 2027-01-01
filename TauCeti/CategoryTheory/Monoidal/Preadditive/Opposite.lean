/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The opposite of a linear monoidal category

The opposite `Cᵒᵖ` of a monoidal category `C` is monoidal, with `op X ⊗ op Y = op (X ⊗ Y)`. If `C`
is preadditive and its tensor product is additive in both variables, the same holds for `Cᵒᵖ`, and
likewise for `R`-linear categories. The instances for the monoidal opposite `Cᴹᵒᵖ`, which reverses
the tensor product instead of the morphisms, are in
`TauCeti.CategoryTheory.Monoidal.Opposite.Linear`.

## Main declarations

* the instances `MonoidalPreadditive Cᵒᵖ` and `MonoidalLinear R Cᵒᵖ`.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The opposite of a monoidal preadditive category is monoidal preadditive. -/
instance monoidalPreadditive_opposite : MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unop_inj (by simp)
  zero_whiskerRight := Quiver.Hom.unop_inj (by simp)
  whiskerLeft_add _ _ := Quiver.Hom.unop_inj (by simp)
  add_whiskerRight _ _ := Quiver.Hom.unop_inj (by simp)

/-- The opposite of a monoidal `R`-linear category is monoidal `R`-linear. -/
instance monoidalLinear_opposite (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    MonoidalLinear R Cᵒᵖ where
  whiskerLeft_smul _ _ _ _ _ := Quiver.Hom.unop_inj (by simp)
  smul_whiskerRight _ _ _ _ _ := Quiver.Hom.unop_inj (by simp)

end CategoryTheory
