/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Extension by zero along maps of site objects

For a map `i : X ⟶ Y`, restriction along `Over.map i` factors through the iterated
slice over `Over.mk i`. This lets us use extension by zero for a single slice projection.
No monomorphism or pullback hypothesis on the site is needed.

## Main results

* `CategoryTheory.Sheaf.overMapLeftAdjoint` and `CategoryTheory.Sheaf.overMapLeftAdjunction`
  construct the left adjoint to restriction and its adjunction.
* `CategoryTheory.Sheaf.preservesFiniteLimits_overMapLeftAdjoint` proves left exactness.
  The left adjoint preserves colimits by adjunction.
* `CategoryTheory.Sheaf.isRightAdjoint_pushforward_overMap` gives the right adjoint instance
  needed to form the canonical pullback of sheaves of modules.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition/Proposition 19.1 and the discussion
  immediately following it, p. 107, for the description of extension by zero on a slice.
-/

public section

open CategoryTheory Limits SheafOfModules

namespace CategoryTheory.Sheaf

universe v u u₁ v₁

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {X Y : C} (i : X ⟶ Y)
  [∀ Z : Over Y, Small.{v} (Z ⟶ Over.mk i)]
  [HasWeakSheafify (J.over Y) AddCommGrpCat.{v}]
  [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- Transport to the iterated slice and extend by zero along its projection. -/
def overMapLeftAdjoint : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Y) :=
  (Sheaf.iteratedSliceEquivalence R (Over.mk i)).functor ⋙
    SheafOfModules.pullback (F := Over.forget (Over.mk i)) (𝟙 ((R.over Y).over (Over.mk i)))

/-- Extension by zero is the composite of slice transport with the projection pullback. -/
theorem overMapLeftAdjoint_def :
    overMapLeftAdjoint.{v} R i =
      (Sheaf.iteratedSliceEquivalence R (Over.mk i)).functor ⋙
        SheafOfModules.pullback (F := Over.forget (Over.mk i)) (𝟙 ((R.over Y).over (Over.mk i))) :=
  (rfl)

/-- Extension by zero along `i` is left adjoint to restriction. -/
def overMapLeftAdjunction : overMapLeftAdjoint.{v} R i ⊣ overMap R i :=
  (((Sheaf.iteratedSliceEquivalence R (Over.mk i)).toAdjunction.comp
    (pullbackPushforwardAdjunction (F := Over.forget (Over.mk i))
      (𝟙 ((R.over Y).over (Over.mk i))))).ofNatIsoLeft
    (eqToIso (R.overMapLeftAdjoint_def i).symm)).ofNatIsoRight (R.overMapIteratedSliceIso i)

/-- The adjunction transports the composite adjunction along the restriction comparison. -/
theorem overMapLeftAdjunction_def :
    overMapLeftAdjunction.{v} R i =
      (((Sheaf.iteratedSliceEquivalence R (Over.mk i)).toAdjunction.comp
        (pullbackPushforwardAdjunction (F := Over.forget (Over.mk i))
          (𝟙 ((R.over Y).over (Over.mk i))))).ofNatIsoLeft
        (eqToIso (R.overMapLeftAdjoint_def i).symm)).ofNatIsoRight (R.overMapIteratedSliceIso i) :=
  (rfl)

variable {M : SheafOfModules.{v} (R.over X)} {N : SheafOfModules.{v} (R.over Y)}

/-- Transpose a map along the composite adjunction, then apply the restriction comparison. -/
theorem overMapLeftAdjunction_homEquiv_apply (f : (R.overMapLeftAdjoint i).obj M ⟶ N) :
    (R.overMapLeftAdjunction i).homEquiv M N f =
      ((Sheaf.iteratedSliceEquivalence R (Over.mk i)).toAdjunction.comp
        (pullbackPushforwardAdjunction (F := Over.forget (Over.mk i))
          (𝟙 ((R.over Y).over (Over.mk i))))).homEquiv M N
          ((eqToIso (R.overMapLeftAdjoint_def i).symm).hom.app M ≫ f) ≫
        (R.overMapIteratedSliceIso i).hom.app N := by
  rw [overMapLeftAdjunction_def, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_ofNatIsoLeft_apply]

/-- For the reverse transpose, first apply the inverse restriction comparison. -/
theorem overMapLeftAdjunction_homEquiv_symm_apply (f : M ⟶ (overMap R i).obj N) :
    ((R.overMapLeftAdjunction i).homEquiv M N).symm f =
      (eqToIso (R.overMapLeftAdjoint_def i).symm).inv.app M ≫
        (((Sheaf.iteratedSliceEquivalence R (Over.mk i)).toAdjunction.comp
          (pullbackPushforwardAdjunction (F := Over.forget (Over.mk i))
            (𝟙 ((R.over Y).over (Over.mk i))))).homEquiv M N).symm
          (f ≫ (R.overMapIteratedSliceIso i).inv.app N) := by
  rw [overMapLeftAdjunction_def, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    Adjunction.homEquiv_ofNatIsoLeft_symm_apply]

/-- Extension by zero along `i` preserves colimits. -/
instance isLeftAdjoint_overMapLeftAdjoint : (overMapLeftAdjoint.{v} R i).IsLeftAdjoint :=
  (R.overMapLeftAdjunction i).isLeftAdjoint

/-- The pushforward defining restriction is a right adjoint, so its pullback exists. -/
instance isRightAdjoint_pushforward_overMap :
    (SheafOfModules.pushforward.{v} (F := Over.map i)
      (Sheaf.pushforwardOverMapIso R i).inv).IsRightAdjoint :=
  (R.overMapLeftAdjunction i).isRightAdjoint

/-- Restriction along a map of site objects is a right adjoint. -/
instance isRightAdjoint_overMap : (overMap.{v} R i).IsRightAdjoint :=
  inferInstanceAs (SheafOfModules.pushforward.{v} (F := Over.map i)
    (Sheaf.pushforwardOverMapIso R i).inv).IsRightAdjoint

/-- Extension by zero along `i` is additive. -/
instance additive_overMapLeftAdjoint : (overMapLeftAdjoint.{v} R i).Additive :=
  (R.overMapLeftAdjunction i).left_adjoint_additive

/-- Extension by zero preserves finite limits since both transport and extension
along the projection do. -/
instance preservesFiniteLimits_overMapLeftAdjoint :
    PreservesFiniteLimits (overMapLeftAdjoint.{v} R i) := by
  unfold overMapLeftAdjoint
  infer_instance

end

end CategoryTheory.Sheaf
