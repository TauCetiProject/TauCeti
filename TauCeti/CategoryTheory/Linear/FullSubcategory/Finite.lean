/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite morphism modules of a full subcategory

Let `C` be a category which is linear over a semiring `R`. The module of morphisms `X ⟶ Y` in a
full subcategory of `C` is the module of morphisms between the underlying objects, by
`CategoryTheory.InducedCategory.homLinearEquiv`. So it is finite over `R` if the latter is, and it
has the same rank.

## Main declarations

* An instance of `Module.Finite R (X ⟶ Y)` for objects `X` and `Y` of a full subcategory.
* `CategoryTheory.ObjectProperty.finrank_hom`: the rank of `X ⟶ Y` is that of `X.obj ⟶ Y.obj`.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] {P : ObjectProperty C} (R : Type*) [Semiring R]
  [Linear R C] (X Y : P.FullSubcategory)

/-- A morphism module of a full subcategory is finite if it is finite in the ambient category. -/
instance finite_hom [Module.Finite R (X.obj ⟶ Y.obj)] : Module.Finite R (X ⟶ Y) :=
  Module.Finite.equiv (InducedCategory.homLinearEquiv (R := R) (X := X) (Y := Y)).symm

/-- A morphism module of a full subcategory has the same rank as in the ambient category. -/
theorem finrank_hom : Module.finrank R (X ⟶ Y) = Module.finrank R (X.obj ⟶ Y.obj) :=
  (InducedCategory.homLinearEquiv (R := R) (X := X) (Y := Y)).finrank_eq

end CategoryTheory.ObjectProperty
