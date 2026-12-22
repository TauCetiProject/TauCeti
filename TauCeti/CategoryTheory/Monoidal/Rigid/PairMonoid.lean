/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The monoid object of an exact pairing

For an exact pairing of `X` with `Y`, the object `X ⊗ Y` is a monoid object, the internal
endomorphism object of `X`: its unit is the coevaluation, and its multiplication
`(X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y` evaluates the two inner factors.

## Main declarations

* `CategoryTheory.ExactPairing.monObj`: the monoid structure on `X ⊗ Y`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- The monoid structure on `X ⊗ Y` for an exact pairing of `X` with `Y`: the unit is the
coevaluation and the multiplication evaluates the two inner factors.

This is not an instance, since `X ⊗ Y` may carry another monoid structure, for instance the
product of monoid structures on `X` and `Y`. -/
@[instance_reducible]
def monObj (P : ExactPairing X Y) : MonObj (X ⊗ Y) where
  one := η_ X Y
  mul := (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
  one_mul := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  mul_one := by
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  mul_assoc := by
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (ε_ X Y ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε_ X Y) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- The unit of the monoid object of an exact pairing is the coevaluation. -/
@[simp] theorem monObj_one (P : ExactPairing X Y) : P.monObj.one = η_ X Y := (rfl)

/-- The multiplication of the monoid object of an exact pairing evaluates the inner factors. -/
theorem monObj_mul (P : ExactPairing X Y) : P.monObj.mul =
    (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) := (rfl)

end CategoryTheory.ExactPairing
