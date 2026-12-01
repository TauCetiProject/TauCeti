/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of functors into functor categories

Additivity of a functor into a functor category can be checked by evaluating at each object.
-/

public section

namespace CategoryTheory.Functor

/-- A functor into a functor category is additive if its evaluations at all objects are additive. -/
theorem additive_of_flip_obj {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive A] [Preadditive D] (T : A ⥤ B ⥤ D)
    [∀ Y, (T.flip.obj Y).Additive] : T.Additive where
  map_add := NatTrans.ext (funext fun Y ↦ (T.flip.obj Y).map_add)

end CategoryTheory.Functor
