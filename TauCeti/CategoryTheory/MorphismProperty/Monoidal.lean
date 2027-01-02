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
# Classes stable under base change are monoidal

In a cartesian monoidal category, the products `X ◁ f` and `f ▷ X` of a morphism `f` with an
object `X` are base changes of `f`. A multiplicative class of morphisms stable under base change,
for example one defined by a right lifting property, is therefore monoidal
(`CategoryTheory.MorphismProperty.IsMonoidal.of_isStableUnderBaseChange`). In particular it is
stable under products of two morphisms, by Mathlib's
`CategoryTheory.MorphismProperty.tensorHom_mem`.
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A multiplicative class of morphisms of a cartesian monoidal category which is stable under
base change is monoidal: it is stable under product with an object on either side. -/
theorem IsMonoidal.of_isStableUnderBaseChange (P : MorphismProperty C) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] : P.IsMonoidal where
  whiskerLeft X _ _ g hg := P.of_isPullback (TauCeti.isPullback_snd_whiskerLeft g X) hg
  whiskerRight f hf Y := P.of_isPullback (TauCeti.isPullback_fst_whiskerRight f Y) hf

end CategoryTheory.MorphismProperty
