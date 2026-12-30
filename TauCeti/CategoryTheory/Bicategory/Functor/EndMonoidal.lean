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
    -- by definition; each `change` restates the axiom in the bicategory.
    { εIso := (F.mapId b).symm
      μIso f g := (F.mapComp f g).symm
      μIso_hom_natural_left η h := by
        change F.map₂ η ▷ F.map h ≫ (F.mapComp _ h).inv =
          (F.mapComp _ h).inv ≫ F.map₂ (η ▷ h)
        simp
      μIso_hom_natural_right h η := by
        change F.map h ◁ F.map₂ η ≫ (F.mapComp h _).inv =
          (F.mapComp h _).inv ≫ F.map₂ (h ◁ η)
        simp
      associativity f g h := by
        change (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫
            F.map₂ (α_ f g h).hom =
          (α_ (F.map f) (F.map g) (F.map h)).hom ≫
            F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv
        simp
      left_unitality f := by
        change (λ_ (F.map f)).hom = (F.mapId b).inv ▷ F.map f ≫
          (F.mapComp (𝟙 b) f).inv ≫ F.map₂ (λ_ f).hom
        simp
      right_unitality f := by
        change (ρ_ (F.map f)).hom = F.map f ◁ (F.mapId b).inv ≫
          (F.mapComp f (𝟙 b)).inv ≫ F.map₂ (ρ_ f).hom
        simp }

/-- The unit comparison of `F.mapFunctor b b` is the inverse of `F.mapId b`. -/
theorem mapFunctor_ε : Functor.LaxMonoidal.ε (F.mapFunctor b b) = (F.mapId b).inv := (rfl)

/-- The oplax unit comparison of `F.mapFunctor b b` is `F.mapId b`. -/
theorem mapFunctor_η : Functor.OplaxMonoidal.η (F.mapFunctor b b) = (F.mapId b).hom := (rfl)

/-- The tensor comparison of `F.mapFunctor b b` is the inverse of `F.mapComp f g`. -/
theorem mapFunctor_μ (f g : b ⟶ b) :
    Functor.LaxMonoidal.μ (F.mapFunctor b b) f g = (F.mapComp f g).inv := (rfl)

/-- The oplax tensor comparison of `F.mapFunctor b b` is `F.mapComp f g`. -/
theorem mapFunctor_δ (f g : b ⟶ b) :
    Functor.OplaxMonoidal.δ (F.mapFunctor b b) f g = (F.mapComp f g).hom := (rfl)

end CategoryTheory.Pseudofunctor
