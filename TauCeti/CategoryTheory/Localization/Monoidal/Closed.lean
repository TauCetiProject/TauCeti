/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Localization.Bousfield

/-!
# Monoidal morphism properties and internal Hom

In a braided category, a multiplicative morphism property that respects isomorphisms is monoidal if
it is stable under tensoring on the left
(`CategoryTheory.MorphismProperty.IsMonoidal.of_whiskerLeft`).

If an object property is closed under internal Hom with a fixed source, its local
equivalences are stable under tensoring on the left by that source. In a braided closed
category, closure under all internal Homs gives a monoidal morphism property.
-/

public section

open CategoryTheory MonoidalCategory

/-- In a braided category, a multiplicative morphism property that respects isomorphisms and is
stable under left whiskering is monoidal. -/
theorem CategoryTheory.MorphismProperty.IsMonoidal.of_whiskerLeft {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] {W : MorphismProperty C} [W.IsMultiplicative]
    [W.RespectsIso] (h : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z), W f → W (X ◁ f)) : W.IsMonoidal where
  whiskerLeft X _ _ f hf := h X f hf
  whiskerRight {X Y} f hf Z := (W.arrow_mk_iso_iff (Arrow.isoMk (β_ X Z) (β_ Y Z))).2 (h Z f hf)

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Local equivalences are stable under left whiskering by `X` if `ihom X` preserves
the object property. -/
theorem isLocal_whiskerLeft_of_ihom (P : ObjectProperty C) (X : C) [Closed X]
    (hP : ∀ ⦃M : C⦄, P M → P ((ihom X).obj M))
    {Y Z : C} (f : Y ⟶ Z) (hf : P.isLocal f) : P.isLocal (X ◁ f) :=
  (ihom.adjunction X).isLocal_map (fun _ hM ↦ hP hM) hf

/-- In a braided closed category, local equivalences for a property preserved by internal
Hom in the second variable form a monoidal morphism property. -/
theorem isLocal_isMonoidal_of_ihom [BraidedCategory C] [MonoidalClosed C]
    (P : ObjectProperty C) (hP : ∀ X ⦃M : C⦄, P M → P ((ihom X).obj M)) :
    P.isLocal.IsMonoidal :=
  .of_whiskerLeft fun X ↦ P.isLocal_whiskerLeft_of_ihom X (hP X)

end CategoryTheory.ObjectProperty
