/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# The section of an element of a cone point

For a cone `c` over a functor `F` to types, `CategoryTheory.Limits.Types.sectionOfCone c` is the
canonical map from the cone point to the sections of `F`. This file shows that its injectivity and
its surjectivity do not change under an isomorphism of cones over an isomorphism of functors.

## Main results

* `CategoryTheory.Limits.Types.surjective_sectionOfCone_iff`,
  `CategoryTheory.Limits.Types.injective_sectionOfCone_iff`: the case of an isomorphism `F ≅ G`, an
  isomorphism of the cone points and compatible projections.
* `CategoryTheory.Limits.Types.surjective_sectionOfCone_mapCone_iff`,
  `CategoryTheory.Limits.Types.injective_sectionOfCone_mapCone_iff`: the case of the images of one
  cone under two isomorphic functors.
-/

public section

universe w v u

namespace CategoryTheory.Limits.Types

variable {J : Type u} [Category.{v} J] {F G : J ⥤ Type w}

/-- The section of an element of a cone point is compatible with an isomorphism of cones over an
isomorphism of functors. -/
theorem sectionsFunctor_mapIso_toEquiv_sectionOfCone (e : F ≅ G) {c : Cone F} {d : Cone G}
    (t : c.pt ≅ d.pt)
    (h : ∀ j, t.hom ≫ d.π.app j = c.π.app j ≫ e.hom.app j) (x : c.pt) :
    ((Functor.sectionsFunctor J).mapIso e).toEquiv (sectionOfCone c x) =
      sectionOfCone d (t.toEquiv x) :=
  Subtype.ext (funext fun j ↦ (ConcreteCategory.congr_hom (h j) x).symm)

/-- For isomorphic cones over isomorphic functors, `sectionOfCone` is surjective for one if and only
if it is surjective for the other. -/
theorem surjective_sectionOfCone_iff (e : F ≅ G) {c : Cone F} {d : Cone G} (t : c.pt ≅ d.pt)
    (h : ∀ j, t.hom ≫ d.π.app j = c.π.app j ≫ e.hom.app j) :
    Function.Surjective (sectionOfCone c) ↔ Function.Surjective (sectionOfCone d) := by
  have key : ((Functor.sectionsFunctor J).mapIso e).toEquiv ∘ sectionOfCone c =
      sectionOfCone d ∘ t.toEquiv := funext (sectionsFunctor_mapIso_toEquiv_sectionOfCone e t h)
  exact (Equiv.comp_surjective _ _).symm.trans ((iff_of_eq (congrArg _ key)).trans
    (Equiv.surjective_comp _ _))

/-- For isomorphic functors `G ≅ G'`, `sectionOfCone` is surjective for the image of a cone under
`G` if and only if it is surjective for the image under `G'`. -/
theorem surjective_sectionOfCone_mapCone_iff {A : Type*} [Category* A] {D : J ⥤ A}
    {G G' : A ⥤ Type w} (e : G ≅ G') (s : Cone D) :
    Function.Surjective (sectionOfCone (G.mapCone s)) ↔
      Function.Surjective (sectionOfCone (G'.mapCone s)) :=
  surjective_sectionOfCone_iff (c := G.mapCone s) (d := G'.mapCone s) (Functor.isoWhiskerLeft D e)
    (e.app s.pt) fun k ↦ (e.hom.naturality (s.π.app k)).symm

/-- For isomorphic cones over isomorphic functors, `sectionOfCone` is injective for one if and only
if it is injective for the other. -/
theorem injective_sectionOfCone_iff (e : F ≅ G) {c : Cone F} {d : Cone G} (t : c.pt ≅ d.pt)
    (h : ∀ j, t.hom ≫ d.π.app j = c.π.app j ≫ e.hom.app j) :
    Function.Injective (sectionOfCone c) ↔ Function.Injective (sectionOfCone d) := by
  have key : ((Functor.sectionsFunctor J).mapIso e).toEquiv ∘ sectionOfCone c =
      sectionOfCone d ∘ t.toEquiv := funext (sectionsFunctor_mapIso_toEquiv_sectionOfCone e t h)
  exact (Equiv.comp_injective _ _).symm.trans ((iff_of_eq (congrArg _ key)).trans
    (Equiv.injective_comp _ _))

/-- For isomorphic functors `G ≅ G'`, `sectionOfCone` is injective for the image of a cone under `G`
if and only if it is injective for the image under `G'`. -/
theorem injective_sectionOfCone_mapCone_iff {A : Type*} [Category* A] {D : J ⥤ A}
    {G G' : A ⥤ Type w} (e : G ≅ G') (s : Cone D) :
    Function.Injective (sectionOfCone (G.mapCone s)) ↔
      Function.Injective (sectionOfCone (G'.mapCone s)) :=
  injective_sectionOfCone_iff (c := G.mapCone s) (d := G'.mapCone s) (Functor.isoWhiskerLeft D e)
    (e.app s.pt) fun k ↦ (e.hom.naturality (s.π.app k)).symm

end CategoryTheory.Limits.Types
