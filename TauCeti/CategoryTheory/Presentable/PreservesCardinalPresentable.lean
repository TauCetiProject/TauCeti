/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable

/-!
# Equivalences preserve presentable objects

This file supplements `Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable`: every
equivalence of categories preserves `κ`-presentable objects.
-/

public section

namespace CategoryTheory.Functor

universe w

/-- An equivalence of categories preserves `κ`-presentable objects. -/
instance (priority := low) preservesCardinalPresentable_of_isEquivalence {C D : Type*}
    [Category* C] [Category* D] (F : C ⥤ D) [F.IsEquivalence] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : F.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_iff_of_isEquivalence X κ F).2 hX

end CategoryTheory.Functor
