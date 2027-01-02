/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal functor of a pseudofunctor on endomorphisms

The endomorphisms of an object of a bicategory form a monoidal category
(`CategoryTheory.EndMonoidal`). A pseudofunctor `F` is a strong monoidal functor from the
endomorphisms of an object `b` to those of `F.obj b`. Its comparison morphisms are the inverses of
`F.mapId b` and `F.mapComp f g`.

## Main declarations

* `CategoryTheory.Pseudofunctor.mapFunctorMonoidal`: the strong monoidal structure on
  `F.mapFunctor b b`, with its four comparison morphisms `mapFunctor_ε`, `mapFunctor_η`,
  `mapFunctor_μ` and `mapFunctor_δ`.
-/

public section

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) (b : B)

/-- A pseudofunctor is a strong monoidal functor on the endomorphisms of each object. -/
instance mapFunctorMonoidal : (F.mapFunctor b b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    -- Tensor products of endomorphisms are composites and tensors of 2-morphisms are whiskerings,
    -- by definition, so the axioms are those of the lax functor `F.toLax`.
    { εIso := (F.mapId b).symm
      μIso f g := (F.mapComp f g).symm
      μIso_hom_natural_left η h := (F.toLax.mapComp_naturality_left η h).symm
      μIso_hom_natural_right h η := (F.toLax.mapComp_naturality_right h η).symm
      associativity f g h := F.toLax.map₂_associator f g h
      left_unitality f := F.toLax.map₂_leftUnitor_hom f
      right_unitality f := F.toLax.map₂_rightUnitor_hom f }

/-- The unit comparison of `F.mapFunctor b b` is the inverse of `F.mapId b`. -/
@[simp]
theorem mapFunctor_ε : Functor.LaxMonoidal.ε (F.mapFunctor b b) = (F.mapId b).inv := (rfl)

/-- The oplax unit comparison of `F.mapFunctor b b` is `F.mapId b`. -/
@[simp]
theorem mapFunctor_η : Functor.OplaxMonoidal.η (F.mapFunctor b b) = (F.mapId b).hom := (rfl)

/-- The tensor comparison of `F.mapFunctor b b` is the inverse of `F.mapComp f g`. -/
@[simp]
theorem mapFunctor_μ (f g : b ⟶ b) :
    Functor.LaxMonoidal.μ (F.mapFunctor b b) f g = (F.mapComp f g).inv := (rfl)

/-- The oplax tensor comparison of `F.mapFunctor b b` is `F.mapComp f g`. -/
@[simp]
theorem mapFunctor_δ (f g : b ⟶ b) :
    Functor.OplaxMonoidal.δ (F.mapFunctor b b) f g = (F.mapComp f g).hom := (rfl)

end CategoryTheory.Pseudofunctor
