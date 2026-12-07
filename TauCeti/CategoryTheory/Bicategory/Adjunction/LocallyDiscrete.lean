/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Adjoints in locally discrete bicategories

An isomorphism of a category gives a left adjoint in its locally discrete bicategory.
This provides the adjoint witnesses for pseudofunctors between locally discrete bicategories,
such as proarrow equipments built from groupoids and core inclusions.
-/

public section

namespace Quiver.Hom

open CategoryTheory CategoryTheory.Bicategory

/-- An isomorphism becomes a left adjoint in the locally discrete bicategory. -/
instance isLeftAdjoint_toLoc {C : Type*} [Category C] {a b : C} (f : a ⟶ b) [IsIso f] :
    IsLeftAdjoint f.toLoc :=
  IsLeftAdjoint.mk (g := (inv f).toLoc)
    { unit := eqToHom (Discrete.ext (IsIso.hom_inv_id f).symm)
      counit := eqToHom (Discrete.ext (IsIso.inv_hom_id f))
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }

end Quiver.Hom
