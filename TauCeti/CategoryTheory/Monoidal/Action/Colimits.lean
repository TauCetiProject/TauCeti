/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor

/-!
# Colimits and monoidal actions

## The tensor self-action

A monoidal category acts on itself by tensoring. The action functor in Mathlib's native
module-object API and the tensor functor have the same objects and maps, but instance search
does not identify them automatically. These instances pass colimit preservation from tensoring
to that self-action, so colimit creation for module objects applies without local adapters.

## Filtered colimits of acting objects

Let `c` be a colimit cocone on a filtered diagram `K` in a category `C` which acts on `D`, where the
action preserves the colimits involved. Two morphisms from a finitely presentable object of `D` to
`K.obj j ⊙ₗ Y`, or to `K.obj j ⊙ₗ K.obj j ⊙ₗ Y`, which agree after passing to `c.pt` already agree
after passing to some later `K.obj k`
(`CategoryTheory.Limits.IsColimit.exists_comp_actionHomLeft_eq` and
`CategoryTheory.Limits.IsColimit.exists_comp_actionHomLeft_actionHomRight_eq`).
-/

public section

universe w v u v' u'

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor self-action preserves every colimit preserved by left tensoring. -/
instance preservesColimit_actionLeft_self {J : Type u'} [Category.{v'} J] (F : J ⥤ C)
    (X : C) [PreservesColimit F (tensorLeft X)] : PreservesColimit F (actionLeft C X) :=
  inferInstanceAs (PreservesColimit F (tensorLeft X))

/-- The tensor self-action preserves the pushout of two morphisms acted on by `X` if left tensoring
preserves the pushout of their whiskerings by `X`. -/
instance preservesColimit_span_actionHomRight_self (X : C) {U Y Z : C} (f : U ⟶ Y) (g : U ⟶ Z)
    [PreservesColimit (span (X ◁ f) (X ◁ g)) (tensorLeft X)] :
    PreservesColimit (span (X ⊴ₗ f) (X ⊴ₗ g)) (actionLeft C X) :=
  inferInstanceAs (PreservesColimit (span (X ◁ f) (X ◁ g)) (tensorLeft X))

/-- The tensor self-action preserves every colimit shape preserved by left tensoring. -/
instance preservesColimitsOfShape_actionLeft_self (J : Type u') [Category.{v'} J]
    (X : C) [PreservesColimitsOfShape J (tensorLeft X)] :
    PreservesColimitsOfShape J (actionLeft C X) :=
  inferInstanceAs (PreservesColimitsOfShape J (tensorLeft X))

/-- As a functor of the acting object, the tensor self-action preserves every colimit shape
preserved by right tensoring. -/
instance preservesColimitsOfShape_actionRight_self (J : Type u') [Category.{v'} J]
    (X : C) [PreservesColimitsOfShape J (tensorRight X)] :
    PreservesColimitsOfShape J (actionRight C X) :=
  inferInstanceAs (PreservesColimitsOfShape J (tensorRight X))

/-- The tensor self-action preserves colimits of every size preserved by left tensoring. -/
instance preservesColimits_actionLeft_self (X : C)
    [PreservesColimitsOfSize.{v', u'} (tensorLeft X)] :
    PreservesColimitsOfSize.{v', u'} (actionLeft C X) where
  preservesColimitsOfShape := inferInstance

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.Limits.IsColimit

open scoped MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalLeftAction C D]
  {J : Type w} [SmallCategory J] [IsFiltered J] {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c)
  {X Y : D} [IsFinitelyPresentable.{w} X] {j : J}

include hc

/-- Let `c` be a colimit cocone on a filtered diagram `K`, whose colimit is preserved by `- ⊙ₗ Y`.
Two morphisms from a finitely presentable object to `K.obj j ⊙ₗ Y` which agree after passing to
`c.pt ⊙ₗ Y` agree after passing to some later `K.obj k ⊙ₗ Y`. -/
theorem exists_comp_actionHomLeft_eq
    [PreservesColimit K (MonoidalLeftAction.actionRight C Y)] (f g : X ⟶ K.obj j ⊙ₗ Y)
    (h : f ≫ c.ι.app j ⊵ₗ Y = g ≫ c.ι.app j ⊵ₗ Y) :
    ∃ (k : J) (u : j ⟶ k), f ≫ K.map u ⊵ₗ Y = g ≫ K.map u ⊵ₗ Y :=
  exists_eq_of_preservesColimit_coyoneda_self
    (isColimitOfPreserves (MonoidalLeftAction.actionRight C Y) hc) f g h

/-- Let `c` be a colimit cocone on a filtered diagram `K`, where the action preserves the colimit of
`K` in the acting object, and that of the diagram of the `K.obj i ⊙ₗ Y` in the other variable. Two
morphisms from a finitely presentable object to `K.obj j ⊙ₗ K.obj j ⊙ₗ Y` which agree after passing
to `c.pt ⊙ₗ c.pt ⊙ₗ Y` agree after passing to some later `K.obj k ⊙ₗ K.obj k ⊙ₗ Y`. -/
theorem exists_comp_actionHomLeft_actionHomRight_eq
    [∀ Z : D, PreservesColimit K (MonoidalLeftAction.actionRight C Z)]
    [∀ Z : C, PreservesColimit (K ⋙ MonoidalLeftAction.actionRight C Y)
      (MonoidalLeftAction.actionLeft D Z)]
    (f g : X ⟶ K.obj j ⊙ₗ K.obj j ⊙ₗ Y)
    (h : f ≫ c.ι.app j ⊵ₗ _ ≫ c.pt ⊴ₗ c.ι.app j ⊵ₗ Y =
      g ≫ c.ι.app j ⊵ₗ _ ≫ c.pt ⊴ₗ c.ι.app j ⊵ₗ Y) :
    ∃ (k : J) (u : j ⟶ k),
      f ≫ K.map u ⊵ₗ _ ≫ K.obj k ⊴ₗ K.map u ⊵ₗ Y =
        g ≫ K.map u ⊵ₗ _ ≫ K.obj k ⊴ₗ K.map u ⊵ₗ Y :=
  -- The objects `K.obj i ⊙ₗ K.obj j ⊙ₗ Y` have colimit `c.pt ⊙ₗ c.pt ⊙ₗ Y` over `J × J`, hence also
  -- over the diagonal, which is final.
  exists_eq_of_preservesColimit_coyoneda_self
    ((Functor.Final.isColimitWhiskerEquiv (Functor.diag J) _).symm
      (isColimitOfPreserves₂ (MonoidalLeftAction.curriedAction C D) hc
        (isColimitOfPreserves (MonoidalLeftAction.actionRight C Y) hc))) f g h

end CategoryTheory.Limits.IsColimit
