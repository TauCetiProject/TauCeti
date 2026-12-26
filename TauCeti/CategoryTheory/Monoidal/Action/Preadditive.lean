/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Additive and linear monoidal left actions

An additive (respectively, linear) action functor preserves the corresponding operations on
morphisms.  For the self-action of a monoidal category, these structures are supplied by
`MonoidalPreadditive` (respectively, `MonoidalLinear`).
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] (A : C)

section Preadditive

variable [Preadditive D] [(actionLeft D A).Additive]

/-- An additive left action preserves addition of morphisms. -/
@[simp] theorem actionHomRight_add {X Y : D} (f g : X ⟶ Y) :
    A ⊴ₗ (f + g) = A ⊴ₗ f + A ⊴ₗ g :=
  (actionLeft D A).map_add

/-- An additive left action preserves negation of morphisms. -/
@[simp] theorem actionHomRight_neg {X Y : D} (f : X ⟶ Y) :
    A ⊴ₗ (-f) = -(A ⊴ₗ f) :=
  (actionLeft D A).map_neg

/-- An additive left action preserves subtraction of morphisms. -/
@[simp] theorem actionHomRight_sub {X Y : D} (f g : X ⟶ Y) :
    A ⊴ₗ (f - g) = A ⊴ₗ f - A ⊴ₗ g :=
  (actionLeft D A).map_sub

/-- An additive left action preserves finite sums of morphisms. -/
@[simp] theorem actionHomRight_sum {X Y : D} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) : A ⊴ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊴ₗ f i :=
  (actionLeft D A).map_sum f s

/-- An additive left action preserves zero morphisms. -/
@[simp] theorem actionHomRight_zero (X Y : D) : A ⊴ₗ (0 : X ⟶ Y) = 0 :=
  (actionLeft D A).map_zero X Y

end Preadditive

section Linear

variable (R : Type*) [Semiring R] [Preadditive D] [Linear R D] [(actionLeft D A).Linear R]

/-- A linear left action preserves scalar multiplication of morphisms. -/
@[simp] theorem actionHomRight_smul {X Y : D} (r : R) (f : X ⟶ Y) :
    A ⊴ₗ (r • f) = r • (A ⊴ₗ f) :=
  (actionLeft D A).map_smul r f

end Linear

section SelfAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]

/-- Left tensoring in a monoidal preadditive category is additive. -/
instance additive_actionLeft_self [MonoidalPreadditive C] (X : C) :
    (actionLeft C X).Additive :=
  inferInstanceAs (tensorLeft X).Additive

/-- Left tensoring in a monoidal preadditive, monoidal linear category is linear. -/
instance linear_actionLeft_self (R : Type*) [Semiring R] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] (X : C) : (actionLeft C X).Linear R :=
  inferInstanceAs ((tensorLeft X).Linear R)

end SelfAction

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
