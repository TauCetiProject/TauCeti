/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfAdditive

/-!
# Monoidal localizations of preadditive categories

Let `L : C ⥤ D` be an additive monoidal functor that is a localization functor for a class of
morphisms with a left calculus of fractions. If the tensor product of `C` is additive in both
variables, then so is that of `D`
(`CategoryTheory.Localization.Monoidal.monoidalPreadditive`). This applies to the localized monoidal
category `CategoryTheory.LocalizedMonoidal L W ε` of an additive localization functor `L`, which
carries the preadditive structure of the target of `L`.
-/

public section

open CategoryTheory CategoryTheory.Functor MonoidalCategory

namespace CategoryTheory.Localization.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.Monoidal] [L.IsLocalization W] [Preadditive C]
  [Preadditive D] [L.Additive]

include L W in
/-- The tensor product of a monoidal localization of preadditive categories is additive if the
tensor product of the source is. -/
lemma monoidalPreadditive [W.HasLeftCalculusOfFractions] [MonoidalPreadditive C] :
    MonoidalPreadditive D := by
  have := essSurj L W
  have hl (X : D) : (tensorLeft X).Additive := by
    have : (L ⋙ tensorLeft (L.obj (L.objPreimage X))).Additive :=
      additive_of_iso (Functor.Monoidal.commTensorLeft L (L.objPreimage X)).symm
    have := (functor_additive_iff L W (tensorLeft (L.obj (L.objPreimage X)))).2 this
    exact additive_of_iso ((curriedTensor D).mapIso (L.objObjPreimageIso X))
  have hr (X : D) : (tensorRight X).Additive := by
    have : (L ⋙ tensorRight (L.obj (L.objPreimage X))).Additive :=
      additive_of_iso (Functor.Monoidal.commTensorRight L (L.objPreimage X)).symm
    have := (functor_additive_iff L W (tensorRight (L.obj (L.objPreimage X)))).2 this
    exact additive_of_iso ((curriedTensor D).flip.mapIso (L.objObjPreimageIso X))
  exact TauCeti.monoidalPreadditive_of_additive D

end CategoryTheory.Localization.Monoidal

namespace CategoryTheory.LocalizedMonoidal

open Localization.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [W.IsMonoidal] {unit : D}
  (ε : L.obj (𝟙_ C) ≅ unit) [Preadditive D]

instance instPreadditive : Preadditive (LocalizedMonoidal L W ε) :=
  inferInstanceAs (Preadditive D)

instance [Preadditive C] [L.Additive] : (toMonoidalCategory L W ε).Additive :=
  inferInstanceAs L.Additive

instance [Preadditive C] [L.Additive] [W.HasLeftCalculusOfFractions] [MonoidalPreadditive C] :
    MonoidalPreadditive (LocalizedMonoidal L W ε) :=
  monoidalPreadditive (toMonoidalCategory L W ε) W

end CategoryTheory.LocalizedMonoidal
