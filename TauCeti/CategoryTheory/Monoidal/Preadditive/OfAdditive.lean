/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Monoidal preadditive categories from additive tensor functors

A monoidal structure on a preadditive category is `MonoidalPreadditive` if tensoring on either side
with a fixed object is an additive functor. This is a converse to Mathlib's instances
`CategoryTheory.tensorLeft_additive` and `CategoryTheory.tensorRight_additive`.

## Main results

* `TauCeti.monoidalPreadditive_of_additive`;
* `TauCeti.monoidalPreadditive_of_braided`: in a braided category, additivity on one side is enough.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

/-- A preadditive monoidal category in which tensoring on either side with a fixed object is an
additive functor is monoidal preadditive. -/
theorem monoidalPreadditive_of_additive (C : Type*) [Category* C] [Preadditive C]
    [MonoidalCategory C] [∀ X : C, (tensorLeft X).Additive] [∀ X : C, (tensorRight X).Additive] :
    MonoidalPreadditive C where
  whiskerLeft_zero := (tensorLeft _).map_zero _ _
  zero_whiskerRight := (tensorRight _).map_zero _ _
  whiskerLeft_add _ _ := (tensorLeft _).map_add
  add_whiskerRight _ _ := (tensorRight _).map_add

/-- A preadditive braided category in which tensoring on the left with a fixed object is an additive
functor is monoidal preadditive. -/
theorem monoidalPreadditive_of_braided (C : Type*) [Category* C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] [∀ X : C, (tensorLeft X).Additive] :
    MonoidalPreadditive C :=
  have (X : C) : (tensorRight X).Additive :=
    Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)
  monoidalPreadditive_of_additive C

end TauCeti
