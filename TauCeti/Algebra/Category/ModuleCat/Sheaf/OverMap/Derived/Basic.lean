/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OverMap.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Exact
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

import TauCeti.CategoryTheory.ObjectProperty.Shift
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-!
# Derived extension by zero along maps of site objects

For any map of site objects, `CategoryTheory.Sheaf.overMapLeftAdjunction` induces a
derived adjunction under the sheafification and smallness assumptions in the example below.

Let `i : X ⟶ Y` be a monomorphism in a site with pullbacks. Suppose that the two
slice sites admit sheafification of abelian groups with the locally bijective
criterion for sheafification equivalences. We work with module sheaves over the
restrictions of a sheaf of rings and assume both derived categories exist.

Given an additive exact left adjoint `L` to restriction along `i`, its derived
functor is fully faithful. Restriction is additive and preserves finite limits
as a pushforward. It preserves colimits as a left adjoint.

## Main results

* `CategoryTheory.Adjunction.fullyFaithfulMapDerivedCategoryLeftOverMap` gives
  full faithfulness of the derived left adjoint.
* `CategoryTheory.Adjunction.isIso_mapDerivedCategory_unit_overMap` proves
  invertibility of the derived unit.
* `CategoryTheory.Adjunction.isZero_overMap_mapDerivedCategory_obj_of_distTriang`
  shows that restriction kills the third object of any distinguished triangle
  starting with the derived counit.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition/Proposition 19.1 and the discussion
  immediately following it, p. 107.
* P. Scholze, *Étale cohomology of diamonds*, Remark 19.3, p. 108, and proof of
  Theorem 19.5(ii), p. 112.
-/

public section

open CategoryTheory Limits Pretriangulated SheafOfModules

namespace CategoryTheory.Adjunction

universe u v u₁ v₁ w₁ w₂

section General

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {X Y : C} (i : X ⟶ Y)
  [∀ Z : Over Y, Small.{v} (Z ⟶ Over.mk i)]
  [HasSheafify (J.over X) AddCommGrpCat.{v}]
  [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{v}]
  [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w₁} (SheafOfModules.{v} (R.over X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{v} (R.over Y))]

noncomputable example :
    (Sheaf.overMapLeftAdjoint.{v} R i).mapDerivedCategory ⊣ (overMap R i).mapDerivedCategory :=
  (R.overMapLeftAdjunction i).mapDerivedCategory

end General

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {X Y : C} {i : X ⟶ Y} [Mono i]
  [HasSheafify (J.over X) AddCommGrpCat.{v}] [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{v}] [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w₁} (SheafOfModules.{v} (R.over X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{v} (R.over Y))]
  {L : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Y)}
  (a : L ⊣ overMap R i)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The derived left adjoint to restriction along a monomorphism is fully faithful. -/
noncomputable def fullyFaithfulMapDerivedCategoryLeftOverMap : L.mapDerivedCategory.FullyFaithful :=
  have : IsIso a.unit :=
    (Adjunction.Triple.mk a (overMapPushforwardAdj R i)).isIso_unit_iff_isIso_counit.mpr
      (isIso_overMapPushforwardAdj_counit R i)
  have := a.fullyFaithfulLOfIsIsoUnit.full
  have := a.fullyFaithfulLOfIsIsoUnit.faithful
  a.fullyFaithfulMapDerivedCategoryLeft

/-- Along a monomorphism, the unit of the derived adjunction for a left adjoint
to slice restriction is an isomorphism. -/
theorem isIso_mapDerivedCategory_unit_overMap : IsIso a.mapDerivedCategory.unit := by
  have := a.fullyFaithfulMapDerivedCategoryLeftOverMap.full
  have := a.fullyFaithfulMapDerivedCategoryLeftOverMap.faithful
  exact a.mapDerivedCategory.unit_isIso_of_L_fully_faithful

/-- Restriction along a monomorphism sends the cone of the derived counit to zero. -/
theorem isZero_overMap_mapDerivedCategory_obj_of_distTriang
    {A B : DerivedCategory (SheafOfModules.{v} (R.over Y))}
    {g : A ⟶ B} {h : B ⟶ (L.mapDerivedCategory.obj
      ((overMap R i).mapDerivedCategory.obj A))⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (a.mapDerivedCategory.counit.app A) g h ∈ distTriang _) :
    IsZero ((overMap R i).mapDerivedCategory.obj B) := by
  have := a.isIso_mapDerivedCategory_unit_overMap
  exact a.mapDerivedCategory.isZero_obj_of_distTriang_counit ht

end CategoryTheory.Adjunction
