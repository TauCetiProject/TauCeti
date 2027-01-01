/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# Monoidal morphism properties in a cartesian monoidal category

A multiplicative class of morphisms of a cartesian monoidal category that is stable under base
change is monoidal: whiskering a morphism with an object is a base change along a projection
(`CategoryTheory.MorphismProperty.IsMonoidal.of_isStableUnderBaseChange`).
-/

public section

namespace CategoryTheory.MorphismProperty

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- In a cartesian monoidal category, a multiplicative class of morphisms that is stable under base
change is stable under whiskering, hence monoidal. -/
instance (priority := 100) IsMonoidal.of_isStableUnderBaseChange (W : MorphismProperty C)
    [W.IsMultiplicative] [W.IsStableUnderBaseChange] : W.IsMonoidal where
  whiskerLeft X _ _ g hg := W.of_isPullback (TauCeti.isPullback_snd_whiskerLeft X g) hg
  whiskerRight f hf Y := W.of_isPullback (TauCeti.isPullback_fst_whiskerRight f Y) hf

end CategoryTheory.MorphismProperty
