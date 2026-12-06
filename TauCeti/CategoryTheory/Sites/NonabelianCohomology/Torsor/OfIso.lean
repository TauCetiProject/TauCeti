/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
import Mathlib.CategoryTheory.Products.Basic

/-!
# Transport of torsors along coefficient isomorphisms

A coefficient isomorphism transports the group action on a torsor and induces the
corresponding change on its nonabelian cohomology class.
-/

public noncomputable section

namespace CategoryTheory.Sheaf

universe w

/-- The inverse of a group-sheaf isomorphism evaluated on sections. -/
def isoInvMulEquivApp {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (U : Cᵒᵖ) :
    H.obj.obj U ≃* G.obj.obj U :=
  (((evaluation Cᵒᵖ GrpCat).obj U).mapIso
    ((sheafToPresheaf J GrpCat).mapIso e.symm)).groupIsoToMulEquiv

/-- The evaluated inverse acts by the inverse coefficient morphism. -/
@[simp]
theorem isoInvMulEquivApp_apply {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (U : Cᵒᵖ)
    (a : H.obj.obj U) : isoInvMulEquivApp e U a = e.inv.hom.app U a := (rfl)

/-- The inverse equivalence acts by the forward coefficient morphism. -/
@[simp]
theorem isoInvMulEquivApp_symm_apply {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (U : Cᵒᵖ)
    (a : G.obj.obj U) : (isoInvMulEquivApp e U).symm a = e.hom.hom.app U a := (rfl)

/-- Transport a torsor along a coefficient isomorphism by acting through its inverse. -/
def Torsor.ofIso {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (P : Sheaf.Torsor G) (e : G ≅ H) :
    Sheaf.Torsor H where
  sheaf := P.sheaf
  mulAction U := MulAction.compHom _ (e.inv.hom.app U).hom
  map_smul U V f a p := by
    -- The transported action evaluates the inverse coefficient map before acting.
    change P.sheaf.obj.map f (e.inv.hom.app U a • p) =
      e.inv.hom.app V (H.obj.map f a) • P.sheaf.obj.map f p
    rw [P.map_smul, NatTrans.naturality_apply]
  coversTop := P.coversTop
  bijective U := (P.bijective U).comp ((isoInvMulEquivApp e U).toEquiv.prodCongr
    (Equiv.refl (P.sheaf.obj.obj U))).bijective

/-- Transport by an isomorphism preserves the underlying sheaf. -/
@[simp]
theorem Torsor.ofIso_sheaf {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (P : Torsor G) (e : G ≅ H) :
    (P.ofIso e).sheaf = P.sheaf := (rfl)

/-- The underlying sheaf isomorphism of a transport of coefficients. -/
def Torsor.ofIsoSheafIso {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (P : Torsor G) (e : G ≅ H) :
    P.sheaf ≅ (P.ofIso e).sheaf :=
  eqToIso (P.ofIso_sheaf e).symm

/-- Under the underlying sheaf isomorphism, the transported action uses the inverse
coefficient map. -/
@[simp]
theorem Torsor.smul_ofIsoSheafIso_hom_app {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (P : Torsor G) (e : G ≅ H)
    (U : Cᵒᵖ) (a : H.obj.obj U) (p : P.sheaf.obj.obj U) :
    a • (P.ofIsoSheafIso e).hom.hom.app U p =
      (P.ofIsoSheafIso e).hom.hom.app U (e.inv.hom.app U a • p) := (rfl)

/-- The inverse sheaf comparison takes the transported action to the original action. -/
@[simp]
theorem Torsor.ofIsoSheafIso_inv_app_smul {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (P : Torsor G) (e : G ≅ H)
    (U : Cᵒᵖ) (a : H.obj.obj U) (p : (P.ofIso e).sheaf.obj.obj U) :
    (P.ofIsoSheafIso e).inv.hom.app U (a • p) =
      e.inv.hom.app U a • (P.ofIsoSheafIso e).inv.hom.app U p := (rfl)

/-- Change of coefficients along an isomorphism takes the class of the transported torsor. -/
theorem NonabelianH1.map_mk_ofIso {C : Type*} [Category* C]
    {J : GrothendieckTopology C} [HasWeakSheafify J (Type w)]
    [J.WEqualsLocallyBijective (Type w)]
    {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (P : Sheaf.Torsor G) :
    Sheaf.NonabelianH1.map e.hom (Sheaf.NonabelianH1.mk P) =
      Sheaf.NonabelianH1.mk (P.ofIso e) := by
  refine Sheaf.NonabelianH1.map_mk_eq_mk (P.ofIsoSheafIso e).hom (fun U g p ↦ ?_)
  have h := (isoInvMulEquivApp e U).apply_symm_apply g
  rw [isoInvMulEquivApp_symm_apply, isoInvMulEquivApp_apply] at h
  rw [Torsor.smul_ofIsoSheafIso_hom_app, h]

end CategoryTheory.Sheaf
