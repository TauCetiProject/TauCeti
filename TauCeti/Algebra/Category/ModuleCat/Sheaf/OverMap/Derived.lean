/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction

import Mathlib.CategoryTheory.Adjunction.Triple
import TauCeti.CategoryTheory.ObjectProperty.Shift

/-!
# Derived extension by zero along a monomorphism of site objects

Let `i : X ⟶ Y` be a monomorphism in a site with pullbacks. Suppose that the two
slice sites admit sheafification of abelian groups with the locally bijective
criterion for sheafification equivalences. We work with module sheaves over the
restrictions of a sheaf of rings and assume both derived categories exist.

Given an additive exact left adjoint `L` to additive exact restriction along `i`,
the adjoint triple with direct image gives an invertible ordinary unit. Homology
detects invertibility of the derived unit. The triangle identity then shows that
restriction inverts the derived counit.

## Main results

* `SheafOfModules.isIso_overMapDerivedUnit` proves invertibility of the derived unit.
* `SheafOfModules.fullyFaithfulOverMapDerivedLeftAdjoint` gives full faithfulness.
* `SheafOfModules.isZero_overMapDerivedCounitCone` shows that restriction kills
  the third object of any distinguished triangle starting with the derived counit.

## References

* P. Scholze, *Étale cohomology of diamonds*, Remark 19.3, p. 108, and proof of
  Theorem 19.5(ii), p. 112.
-/

public section

open CategoryTheory Limits Pretriangulated

namespace SheafOfModules

universe u v u₁ v₁ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {X Y : C} {i : X ⟶ Y} [Mono i]
  [HasSheafify (J.over X) AddCommGrpCat.{v}] [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{v}] [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w₁} (SheafOfModules.{v} (R.over X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{v} (R.over Y))]
  {L : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Y)}
  (a : L ⊣ overMap R i)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [(overMap.{v} R i).Additive] [PreservesFiniteLimits (overMap.{v} R i)]
  [PreservesFiniteColimits (overMap.{v} R i)]

/-- Along a monomorphism, the unit of the derived adjunction for a left adjoint
to slice restriction is an isomorphism. -/
theorem isIso_overMapDerivedUnit : IsIso a.mapDerivedCategory.unit := by
  have h : IsIso a.unit :=
    (Adjunction.Triple.mk a (overMapPushforwardAdj R i)).isIso_unit_iff_isIso_counit.mpr
      (isIso_overMapPushforwardAdj_counit R i)
  exact (NatTrans.isIso_iff_isIso_app _).mpr fun K ↦
    (a.isIso_mapDerivedCategory_unit_app_iff K).mpr fun _ ↦ inferInstance

/-- The derived left adjoint to restriction along a monomorphism is fully faithful. -/
noncomputable def fullyFaithfulOverMapDerivedLeftAdjoint : L.mapDerivedCategory.FullyFaithful :=
  haveI := isIso_overMapDerivedUnit a
  a.mapDerivedCategory.fullyFaithfulLOfIsIsoUnit

/-- Restriction along a monomorphism sends the cone of the derived counit to zero. -/
theorem isZero_overMapDerivedCounitCone
    {A B : DerivedCategory (SheafOfModules.{v} (R.over Y))}
    {g : A ⟶ B} {h : B ⟶ (L.mapDerivedCategory.obj
      ((overMap R i).mapDerivedCategory.obj A))⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (a.mapDerivedCategory.counit.app A) g h ∈ distTriang _) :
    IsZero ((overMap R i).mapDerivedCategory.obj B) := by
  have := isIso_overMapDerivedUnit a
  apply a.mapDerivedCategory.isZero_obj_obj₃_of_isIso_map ht
  rw [Triangle.mk_mor₁]
  exact (isIso_comp_left_iff (a.mapDerivedCategory.unit.app
    ((overMap R i).mapDerivedCategory.obj A)) _).mp (by
      rw [a.mapDerivedCategory.right_triangle_components]
      exact IsIso.id _)

end SheafOfModules
