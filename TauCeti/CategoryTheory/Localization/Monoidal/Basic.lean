/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal morphism properties in braided categories

A morphism property of a monoidal category is monoidal
(`CategoryTheory.MorphismProperty.IsMonoidal`) if it is multiplicative and stable under tensoring
with objects on both sides. In a braided category it suffices to check one side, if the property
respects isomorphisms.

## Main results

* `CategoryTheory.MorphismProperty.IsMonoidal.of_whiskerLeft`.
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
