/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Exact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

/-!
# Extension by zero along maps of site objects

For a map `i : X ⟶ Y`, restriction along `Over.map i` factors through the iterated
slice over `Over.mk i`. This lets us use extension by zero for a single slice projection.
No monomorphism or pullback hypothesis on the site is needed.

## Main results

* `SheafOfModules.overMapLeftAdjoint` and `SheafOfModules.overMapLeftAdjunction` construct
  the left adjoint to restriction and its adjunction.
* `SheafOfModules.preservesFiniteLimits_overMapLeftAdjoint` proves left exactness.
  The left adjoint preserves colimits by adjunction.
* `SheafOfModules.preservesFiniteColimits_overMap` gives right exactness of restriction.
* `SheafOfModules.overMapDerivedAdjunction` gives the derived adjunction. The derived left
  adjoint is t-exact by `CategoryTheory.Functor.tExact_mapDerivedCategory`.

## References

* P. Scholze, *Étale cohomology of diamonds* (2026), Remark 19.3, p. 108, and proof of
  Theorem 19.5(ii), p. 112.
-/

public section

open CategoryTheory Limits

namespace SheafOfModules

universe v u u₁ v₁ w₁ w₂

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {X Y : C} (i : X ⟶ Y)

/-- Restriction to the iterated slice followed by transport back to the slice over
`X` agrees with restriction along `i`. -/
private def overMapIteratedSliceIso :
    overFunctor.{v} (R.over Y) (Over.mk i) ⋙
      (Sheaf.iteratedSliceEquivalence R (Over.mk i)).inverse ≅ overMap R i := by
  rw [Sheaf.iteratedSliceEquivalence_inverse]
  -- By Over.iteratedSliceBackward_forget the composite site functor is definitionally
  -- Over.map i. Both coefficient maps are the identity on sections.
  exact pushforwardComp (F := (Over.iteratedSliceEquiv (Over.mk i)).inverse)
    (G := Over.forget (Over.mk i)) (S := R.over (Over.mk i).left)
    (R := (R.over Y).over (Over.mk i)) (R' := R.over Y) (𝟙 _) (𝟙 _) ≪≫
    pushforwardCongr (F := Over.map i) (ψ := (Sheaf.pushforwardOverMapIso R i).inv)
      (by
        ext : 3
        rename_i x
        exact Category.id_comp (𝟙 (R.obj.obj (Opposite.op x.unop.left))))

section LeftAdjoint

variable [∀ Z : Over Y, Small.{v} (Z ⟶ Over.mk i)]
  [HasWeakSheafify (J.over Y) AddCommGrpCat.{v}]
  [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- Transport to the iterated slice and extend by zero along its projection. -/
def overMapLeftAdjoint : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Y) :=
  (Sheaf.iteratedSliceEquivalence R (Over.mk i)).functor ⋙
    pullback (F := Over.forget (Over.mk i)) (𝟙 ((R.over Y).over (Over.mk i)))

/-- Extension by zero along `i` is left adjoint to restriction. -/
def overMapLeftAdjunction : overMapLeftAdjoint.{v} R i ⊣ overMap R i :=
  ((Sheaf.iteratedSliceEquivalence R (Over.mk i)).toAdjunction.comp
    (pullbackPushforwardAdjunction (F := Over.forget (Over.mk i))
      (𝟙 ((R.over Y).over (Over.mk i))))).ofNatIsoRight (overMapIteratedSliceIso R i)

/-- Extension by zero along `i` preserves colimits. -/
instance isLeftAdjoint_overMapLeftAdjoint : (overMapLeftAdjoint.{v} R i).IsLeftAdjoint :=
  (overMapLeftAdjunction R i).isLeftAdjoint

/-- Extension by zero along `i` is additive. -/
instance additive_overMapLeftAdjoint : (overMapLeftAdjoint.{v} R i).Additive :=
  (overMapLeftAdjunction R i).left_adjoint_additive

/-- Extension by zero preserves finite limits since both transport and extension
along the projection do. -/
instance preservesFiniteLimits_overMapLeftAdjoint :
    PreservesFiniteLimits (overMapLeftAdjoint.{v} R i) := by
  unfold overMapLeftAdjoint
  infer_instance

end LeftAdjoint

/-- Restriction along `i` preserves finite colimits by the iterated slice comparison. -/
instance preservesFiniteColimits_overMap
    [HasWeakSheafify (J.over Y) AddCommGrpCat.{v}]
    [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasWeakSheafify ((J.over Y).over (Over.mk i)) AddCommGrpCat.{v}]
    [((J.over Y).over (Over.mk i)).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    PreservesFiniteColimits (overMap.{v} R i) :=
  preservesFiniteColimits_of_natIso (overMapIteratedSliceIso R i)

/-- The adjunction of extension by zero and restriction on derived categories.
The left adjoint is t-exact for the canonical t-structures. -/
def overMapDerivedAdjunction
    [∀ Z : Over Y, Small.{v} (Z ⟶ Over.mk i)]
    [HasSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasSheafify (J.over Y) AddCommGrpCat.{v}]
    [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasWeakSheafify ((J.over Y).over (Over.mk i)) AddCommGrpCat.{v}]
    [((J.over Y).over (Over.mk i)).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasDerivedCategory.{w₁} (SheafOfModules.{v} (R.over X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{v} (R.over Y))] :
    (overMapLeftAdjoint.{v} R i).mapDerivedCategory ⊣ (overMap R i).mapDerivedCategory :=
  (overMapLeftAdjunction R i).mapDerivedCategory

end

end SheafOfModules
