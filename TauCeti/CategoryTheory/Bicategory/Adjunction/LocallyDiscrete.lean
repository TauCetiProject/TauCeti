/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor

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
-- Exposed because Lean 4's `module` system requires `@[expose]` for `@[simps]` and to state the
-- dependent `unit`/`counit` projections (whose types mention `hom` and `inv`) without casts,
-- as in `Bicategory.Equivalence.symm`.
@[expose, simps]
def toLocEquivalence {C : Type*} [Category* C] {a b : C} (g : a ≅ b) :
    (⟨a⟩ : LocallyDiscrete C) ≌ ⟨b⟩ where
  hom := g.hom.toLoc
  inv := g.inv.toLoc
  unit := eqToIso (Discrete.ext g.hom_inv_id.symm)
  counit := eqToIso (Discrete.ext g.inv_hom_id)
  left_triangle := Iso.ext (Subsingleton.elim _ _)

end CategoryTheory.Iso

namespace CategoryTheory.Pseudofunctor

open Bicategory

/-- The unit of `F.mapEquivalence g.toLocEquivalence` expresses the composition comparison at
`g.hom ≫ g.inv = 𝟙 p` via `F.mapComp'`. -/
lemma mapEquivalence_toLocEquivalence_unit {Γ : Type*} [Category* Γ] {B : Type*} [Bicategory B]
    (F : LocallyDiscrete Γ ⥤ᵖ B) {p q : Γ} (g : p ≅ q) :
    (F.mapEquivalence g.toLocEquivalence).unit =
      (F.mapId ⟨p⟩).symm ≪≫
        F.mapComp' g.hom.toLoc g.inv.toLoc (𝟙 (⟨p⟩ : LocallyDiscrete Γ))
          (Discrete.ext g.hom_inv_id) :=
  rfl

/-- The counit of `F.mapEquivalence g.toLocEquivalence` expresses the composition comparison at
`g.inv ≫ g.hom = 𝟙 q` via `F.mapComp'`. -/
lemma mapEquivalence_toLocEquivalence_counit {Γ : Type*} [Category* Γ] {B : Type*} [Bicategory B]
    (F : LocallyDiscrete Γ ⥤ᵖ B) {p q : Γ} (g : p ≅ q) :
    (F.mapEquivalence g.toLocEquivalence).counit =
      (F.mapComp' g.inv.toLoc g.hom.toLoc (𝟙 (⟨q⟩ : LocallyDiscrete Γ))
        (Discrete.ext g.inv_hom_id)).symm ≪≫ F.mapId ⟨q⟩ := by
  ext
  -- Both sides are `(F.mapComp g.inv.toLoc g.hom.toLoc).inv ≫ F.map₂ (eqToHom _) ≫ (F.mapId _).hom`
  -- after reassociating `Iso.trans`.
  exact (Category.assoc _ _ _).symm

end CategoryTheory.Pseudofunctor
