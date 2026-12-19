/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-!
# Natural comparisons with the fourth right dual

A natural double-dual comparison gives a natural fourth-dual comparison by composing with
inverse right-adjoint mates at right duals. Only right rigidity is required; monoidality is
not asserted.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

/-- A natural double-dual comparison induces a natural fourth-dual comparison by taking
inverse right-adjoint mates at right duals. No monoidality hypothesis is used. -/
noncomputable def fourthDualNatIsoOfDoubleDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) :
    𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  NatIso.ofComponents
    (fun X ↦ (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
      Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm)
    (fun {X Y} (f : X ⟶ Y) ↦ by
      -- `rw` and `simp` cannot identify the opaque dual-functor objects with iterated
      -- right duals at implicit transparency; `erw` unfolds these object aliases.
      erw [Iso.trans_hom, Iso.trans_hom, Iso.rightAdjointMate_hom,
        Iso.rightAdjointMate_hom, Iso.symm_hom, Iso.symm_hom]
      let ax : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
      let ay : Y ⟶ (Yᘁ : C)ᘁ := a.hom.app Y
      let ux : (((Xᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) := a.inv.app (Xᘁ : C)
      let uy : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Yᘁ : C) := a.inv.app (Yᘁ : C)
      have h0 : fᘁᘁᘁ ≫ ux = uy ≫ fᘁ := a.inv.naturality (rightAdjointMate f)
      have h := congrArg
        (fun g : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) ↦ rightAdjointMate g) h0
      simp only [comp_rightAdjointMate] at h
      have ha : f ≫ ay = ax ≫ fᘁᘁ := a.hom.naturality f
      -- The dual functor objects and iterated right duals agree by unfolding; the typed
      -- local components make that identification explicit before using naturality.
      change f ≫ ay ≫ uyᘁ = (ax ≫ uxᘁ) ≫ fᘁᘁᘁᘁ
      rw [← Category.assoc, ha, Category.assoc, ← h, ← Category.assoc])

/-- The fourth-dual construction has the prescribed component isomorphisms. -/
theorem fourthDualNatIsoOfDoubleDual_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).app X =
      (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
        Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm := by
  rfl

/-- The forward component is the double-dual component followed by the inverse dual mate. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_hom_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app X =
      a.hom.app X ≫ (a.inv.app (Xᘁ : C))ᘁ := by
  rw [← Iso.app_hom, fourthDualNatIsoOfDoubleDual_app]
  -- The mate's object arguments use dual-functor aliases, so implicit rewriting fails.
  erw [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom]
  rfl

/-- The inverse component reverses the two comparisons. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_inv_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).inv.app X =
      (a.hom.app (Xᘁ : C))ᘁ ≫ a.inv.app X := by
  rw [← Iso.app_inv, fourthDualNatIsoOfDoubleDual_app]
  -- As in the forward component, explicitly unfold the dual-functor object aliases.
  erw [Iso.trans_inv, Iso.rightAdjointMate_inv, Iso.symm_inv]
  rfl

/-- Naturality of a double-dual comparison makes its component at the double dual
agree with the double right-adjoint mate of its original component. -/
theorem doubleRightDualComparison_hom_app_doubleRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    a.hom.app ((Xᘁ : C)ᘁ) = (a.hom.app X)ᘁᘁ := by
  let x : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
  have hx : IsIso x := by
    change IsIso (a.hom.app X)
    infer_instance
  have h := a.hom.naturality x
  -- Identify the double-dual functor objects before cancelling the comparison.
  change x ≫ a.hom.app ((Xᘁ : C)ᘁ) = x ≫ xᘁᘁ at h
  exact (cancel_epi x).1 h

/-- The inverse comparison is compatible with taking the double right-adjoint mate. -/
theorem doubleRightDualComparison_inv_app_doubleRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    a.inv.app ((Xᘁ : C)ᘁ) = (a.inv.app X)ᘁᘁ := by
  let x : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
  let z : (Xᘁ : C)ᘁ ⟶ X := a.inv.app X
  have hzx : z ≫ x = 𝟙 ((Xᘁ : C)ᘁ) := a.inv_hom_id_app X
  apply (cancel_mono (a.hom.app ((Xᘁ : C)ᘁ))).1
  rw [Iso.inv_hom_id_app, doubleRightDualComparison_hom_app_doubleRightDual]
  -- Unfold the functor-object aliases after rewriting its component.
  change 𝟙 _ = rightAdjointMate (rightAdjointMate z) ≫
    rightAdjointMate (rightAdjointMate x)
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, hzx,
    rightAdjointMate_id, rightAdjointMate_id]

/-- The induced fourth-dual comparison at a right dual is the mate of its inverse.
No monoidality or trace normalization is needed for this duality compatibility. -/
theorem fourthDualNatIsoOfDoubleDual_hom_app_rightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app (Xᘁ : C) =
      ((fourthDualNatIsoOfDoubleDual a).inv.app X)ᘁ := by
  let y : (Xᘁ : C) ⟶ (((Xᘁ : C)ᘁ : C)ᘁ) := a.hom.app (Xᘁ : C)
  let z : (Xᘁ : C)ᘁ ⟶ X := a.inv.app X
  have hy : a.hom.app ((((Xᘁ : C)ᘁ : C)ᘁ)) = yᘁᘁ :=
    doubleRightDualComparison_hom_app_doubleRightDual a (Xᘁ : C)
  let w : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ (Xᘁ : C)ᘁ :=
    a.inv.app ((Xᘁ : C)ᘁ)
  have hz : w = zᘁᘁ :=
    doubleRightDualComparison_inv_app_doubleRightDual a X
  have hn := a.hom.naturality (rightAdjointMate z)
  change rightAdjointMate z ≫ a.hom.app ((((Xᘁ : C)ᘁ : C)ᘁ)) =
    y ≫ rightAdjointMate (rightAdjointMate (rightAdjointMate z)) at hn
  rw [hy] at hn
  rw [fourthDualNatIsoOfDoubleDual_hom_app, fourthDualNatIsoOfDoubleDual_inv_app]
  -- The components use composite-functor objects rather than concrete iterated duals.
  change y ≫ wᘁ = (yᘁ ≫ z)ᘁ
  rw [comp_rightAdjointMate, hz]
  exact hn.symm

/-- The induced fourth-dual comparison commutes with taking the double right dual. -/
theorem fourthDualNatIsoOfDoubleDual_hom_app_doubleRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app ((Xᘁ : C)ᘁ) =
      ((fourthDualNatIsoOfDoubleDual a).hom.app X)ᘁᘁ := by
  let x : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
  let y : (((Xᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) := a.inv.app (Xᘁ : C)
  have hx : a.hom.app ((Xᘁ : C)ᘁ) = xᘁᘁ :=
    doubleRightDualComparison_hom_app_doubleRightDual a X
  have hy : a.inv.app ((((Xᘁ : C)ᘁ : C)ᘁ)) = yᘁᘁ :=
    doubleRightDualComparison_inv_app_doubleRightDual a (Xᘁ : C)
  rw [fourthDualNatIsoOfDoubleDual_hom_app, fourthDualNatIsoOfDoubleDual_hom_app]
  -- Identify the iterated functor objects before rewriting the components.
  change a.hom.app ((Xᘁ : C)ᘁ) ≫ (a.inv.app ((((Xᘁ : C)ᘁ : C)ᘁ)))ᘁ = (x ≫ yᘁ)ᘁᘁ
  rw [hx, hy]
  simp only [comp_rightAdjointMate]
  rfl

end TauCeti
