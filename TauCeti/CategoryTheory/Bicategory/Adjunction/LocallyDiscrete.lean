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

An isomorphism of a category gives an adjoint equivalence (`CategoryTheory.Iso.toLocEquivalence`)
and in particular a left adjoint (`Quiver.Hom.isLeftAdjoint_toLoc`) in its locally discrete
bicategory. This provides the adjoint and equivalence witnesses for pseudofunctors out of or
between locally discrete bicategories, such as proarrow equipments built from groupoids and core
inclusions, or transport equivalences along parameter isomorphisms.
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

namespace CategoryTheory.Iso

open CategoryTheory.Bicategory

/-- An isomorphism in a category becomes an adjoint equivalence in its locally discrete
bicategory. -/
-- The body is exposed so that `hom`, `inv`, `unit`, and `counit` reduce to the promoted
-- isomorphism data in downstream statements.
@[expose, simps]
def toLocEquivalence {C : Type*} [Category* C] {a b : C} (g : a ≅ b) :
    (⟨a⟩ : LocallyDiscrete C) ≌ ⟨b⟩ where
  hom := g.hom.toLoc
  inv := g.inv.toLoc
  unit := eqToIso (Discrete.ext g.hom_inv_id.symm)
  counit := eqToIso (Discrete.ext g.inv_hom_id)
  left_triangle := Iso.ext (Subsingleton.elim _ _)

end CategoryTheory.Iso
