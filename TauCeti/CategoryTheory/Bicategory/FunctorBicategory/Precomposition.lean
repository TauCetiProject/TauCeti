/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp

/-!
# Precomposition on adjoint equivalences of pseudofunctors

For `P : B ⥤ᵖ B'`, precomposition `Pseudofunctor.precomp C P : (B' ⥤ᵖ C) ⥤ᵖ (B ⥤ᵖ C)` sends an
adjoint equivalence `e : F ≌ G` of pseudofunctors to an adjoint equivalence whose unit and
counit have components `e.unit.hom.as.app (P.obj a)` and `e.counit.hom.as.app (P.obj a)`
(`precomp_mapEquivalence_unit_hom_as_app` and `precomp_mapEquivalence_counit_hom_as_app`).

In particular, restriction of category-valued families along a functor of parameter
groupoids also restricts their morphisms and all comparison cells. This is needed to
transport coherent families, rather than just their values at objects.

The construction extends `Pseudofunctor.whiskerLeft` using Mathlib's bicategory of
pseudofunctors with strong transformations and modifications.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press
  (2021), for the bicategory of pseudofunctors and precomposition.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  (P : B ⥤ᵖ B')

/-- Restricting an adjoint equivalence evaluates its unit at the image object. -/
theorem precomp_mapEquivalence_unit_hom_as_app {F G : B' ⥤ᵖ C}
    (e : F ≌ G) (a : B) :
    ((precomp C P).mapEquivalence e).unit.hom.as.app a =
      e.unit.hom.as.app (P.obj a) := by
  simp only [mapEquivalence_unit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    homCategory_comp_as_app]
  simp only [whiskerLeftId_inv_as_app, whiskerLeftComp_hom_as_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Restricting an adjoint equivalence evaluates its counit at the image object. -/
theorem precomp_mapEquivalence_counit_hom_as_app {F G : B' ⥤ᵖ C}
    (e : F ≌ G) (a : B) :
    ((precomp C P).mapEquivalence e).counit.hom.as.app a =
      e.counit.hom.as.app (P.obj a) := by
  simp only [mapEquivalence_counit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    homCategory_comp_as_app]
  simp only [whiskerLeftId_hom_as_app, whiskerLeftComp_inv_as_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

end CategoryTheory.Pseudofunctor
