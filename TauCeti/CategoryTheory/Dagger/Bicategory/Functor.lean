/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EndMonoidal
public import TauCeti.CategoryTheory.Dagger.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Dagger pseudofunctors

A pseudofunctor `F` between bicategories with daggers on their Hom categories is a *dagger
pseudofunctor* when it commutes with the dagger of 2-morphisms and its comparison 2-morphisms
`F (𝟙 a) ⟶ 𝟙 (F a)` and `F (f ≫ g) ⟶ F f ≫ F g` are unitary. Identities and composites are dagger
pseudofunctors.

On the endomorphisms of an object, a dagger pseudofunctor is a unitary monoidal functor that
preserves daggers.

## Main declarations

* `CategoryTheory.Pseudofunctor.IsDagger`: the condition on a pseudofunctor, with instances for
  identities and composites.
* `CategoryTheory.Pseudofunctor.dagger_mapId_hom`,
  `CategoryTheory.Pseudofunctor.dagger_mapComp_hom`: the daggers of the comparison 2-morphisms
  are their inverses.
* `CategoryTheory.Pseudofunctor.mapFunctor_preservesDagger`,
  `CategoryTheory.Pseudofunctor.mapFunctor_isUnitaryMonoidal`: the properties of the functors
  on Hom categories.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, for the C*-algebraic case.
-/

public section

open CategoryTheory Bicategory TauCeti

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, DaggerCategory (a ⟶ b)]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, DaggerCategory (a ⟶ b)]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, DaggerCategory (a ⟶ b)]

/-- A pseudofunctor is a dagger pseudofunctor when it commutes with daggers of 2-morphisms and its
comparison 2-morphisms for identities and composites are unitary. -/
class IsDagger (F : B ⥤ᵖ C) : Prop where
  /-- Mapping a 2-morphism commutes with taking its dagger. -/
  map₂_dagger (F) : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    F.map₂ (dagger η) = dagger (F.map₂ η)
  /-- The comparison 2-morphisms for identities are unitary. -/
  isUnitary_mapId_hom (F) : ∀ a : B, IsUnitary (F.mapId a).hom
  /-- The comparison 2-morphisms for composites are unitary. -/
  isUnitary_mapComp_hom (F) : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    IsUnitary (F.mapComp f g).hom

export IsDagger (map₂_dagger isUnitary_mapId_hom isUnitary_mapComp_hom)

attribute [simp, grind =] map₂_dagger
attribute [simp] isUnitary_mapId_hom isUnitary_mapComp_hom

section

variable (F : B ⥤ᵖ C) [F.IsDagger] {a b c : B}

/-- The dagger of an identity comparison 2-morphism is its inverse. -/
@[simp, grind =] theorem dagger_mapId_hom (a : B) : dagger (F.mapId a).hom = (F.mapId a).inv :=
  (F.mapId a).dagger_hom_eq_inv_of_isUnitary (F.isUnitary_mapId_hom a)

/-- The dagger of an inverse identity comparison 2-morphism is the comparison 2-morphism. -/
@[simp, grind =] theorem dagger_mapId_inv (a : B) : dagger (F.mapId a).inv = (F.mapId a).hom := by
  rw [← dagger_mapId_hom, dagger_dagger]

/-- The dagger of a composition comparison 2-morphism is its inverse. -/
@[simp, grind =] theorem dagger_mapComp_hom (f : a ⟶ b) (g : b ⟶ c) :
    dagger (F.mapComp f g).hom = (F.mapComp f g).inv :=
  (F.mapComp f g).dagger_hom_eq_inv_of_isUnitary (F.isUnitary_mapComp_hom f g)

/-- The dagger of an inverse composition comparison 2-morphism is the comparison 2-morphism. -/
@[simp, grind =] theorem dagger_mapComp_inv (f : a ⟶ b) (g : b ⟶ c) :
    dagger (F.mapComp f g).inv = (F.mapComp f g).hom := by
  rw [← dagger_mapComp_hom, dagger_dagger]

/-- Inverse identity comparison 2-morphisms are unitary. -/
@[simp] theorem isUnitary_mapId_inv (a : B) : IsUnitary (F.mapId a).inv := by
  simpa using (F.isUnitary_mapId_hom a).dagger

/-- Inverse composition comparison 2-morphisms are unitary. -/
@[simp] theorem isUnitary_mapComp_inv (f : a ⟶ b) (g : b ⟶ c) :
    IsUnitary (F.mapComp f g).inv := by
  simpa using (F.isUnitary_mapComp_hom f g).dagger

/-- A dagger pseudofunctor preserves daggers on each Hom category. -/
instance mapFunctor_preservesDagger (a b : B) : (F.mapFunctor a b).PreservesDagger where
  map_dagger η := F.map₂_dagger η

/-- A dagger pseudofunctor is unitary monoidal on the endomorphisms of each object. -/
instance mapFunctor_isUnitaryMonoidal (b : B) : (F.mapFunctor b b).IsUnitaryMonoidal where
  isUnitary_ε := F.isUnitary_mapId_inv b
  isUnitary_μ f g := F.isUnitary_mapComp_inv f g

/-- Dagger pseudofunctors take unitary 2-morphisms to unitary 2-morphisms. -/
theorem map₂_isUnitary {f g : a ⟶ b} {η : f ⟶ g} (hη : IsUnitary η) : IsUnitary (F.map₂ η) :=
  (F.mapFunctor a b).map_isUnitary hη

end

/-- The identity pseudofunctor is a dagger pseudofunctor. -/
instance id_isDagger : (Pseudofunctor.id B).IsDagger where
  map₂_dagger _ := (rfl)
  isUnitary_mapId_hom a := IsUnitary.id (𝟙 a)
  isUnitary_mapComp_hom f g := IsUnitary.id (f ≫ g)

/-- Composites of dagger pseudofunctors are dagger pseudofunctors. -/
instance comp_isDagger (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) [F.IsDagger] [G.IsDagger] :
    (F.comp G).IsDagger where
  map₂_dagger η := (congrArg G.map₂ (F.map₂_dagger η)).trans (G.map₂_dagger (F.map₂ η))
  isUnitary_mapId_hom a := by
    rw [comp_mapId_hom]
    exact (G.map₂_isUnitary (F.isUnitary_mapId_hom a)).comp (G.isUnitary_mapId_hom _)
  isUnitary_mapComp_hom f g := by
    rw [comp_mapComp_hom]
    exact (G.map₂_isUnitary (F.isUnitary_mapComp_hom f g)).comp (G.isUnitary_mapComp_hom _ _)

end CategoryTheory.Pseudofunctor
