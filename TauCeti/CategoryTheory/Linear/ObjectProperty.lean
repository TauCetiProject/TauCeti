/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linearity of the lift of a functor to a full subcategory

If the values of an `R`-linear functor `F : D ⥤ C` satisfy a property `P` of objects of `C`, then
the lift `P.lift F hF : D ⥤ P.FullSubcategory` is `R`-linear
(`CategoryTheory.ObjectProperty.lift_linear`). Mathlib has the corresponding instances for additive
functors and for the inclusion `P.ι`.
-/

public section

namespace CategoryTheory.ObjectProperty

/-- The lift of an `R`-linear functor to a full subcategory is `R`-linear. -/
instance lift_linear {R : Type*} [Semiring R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (P : ObjectProperty C) (F : D ⥤ C)
    [F.Linear R] (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Linear R where
  map_smul f r := P.hom_ext (F.map_smul r f)

end CategoryTheory.ObjectProperty
