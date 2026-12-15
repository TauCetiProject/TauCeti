/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict

/-!
# Equivalences of categories of torsors

This file gives two equivalences between categories of torsors under sheaves of groups.

* An isomorphism `α : G ≅ G'` of sheaves of groups gives an equivalence
  `CategoryTheory.Sheaf.Torsor.congr α` between `G`-torsors and `G'`-torsors. It keeps the
  underlying sheaf and lets a section `g'` of `G'` act through `α⁻¹ g'`. Unlike the extension of
  the structure group `Torsor.map`, which is defined by a contracted product and a
  sheafification, it keeps the underlying sheaf unchanged, so that its sections and its action
  are computed definitionally.
* For an equivalence `e : C ≌ D` of sites along whose inverse `D` is a dense subsite of `C` (so
  both functors are continuous and cocontinuous), restriction along `e.functor`
  (`CategoryTheory.Sheaf.Torsor.restrictFunctor`) is an equivalence from torsors under a sheaf of
  groups `H` on `D` to torsors under its restriction to `C` (the instance
  `Torsor.isEquivalence_restrictFunctor`, and `Torsor.isEquivalence_restrictFunctor_inverse` for
  `e.inverse`). It is fully faithful because restriction of sheaves along `e.functor` is an
  equivalence and equivariance can be checked over the objects `e.functor.obj X`, which exhaust `D`
  up to isomorphism. A torsor `P'` on `C` is the restriction of the torsor
  `Torsor.restrictInverse P'`: its restriction along `e.inverse`, on which `H` acts through the
  counit of `e`.

These equivalences compare the fibres of the stack of torsors
`CategoryTheory.Sheaf.torsorPseudofunctor`, which are torsors on iterated slice sites, with
torsors on equivalent sites.
-/

public section

open CategoryTheory Opposite

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf.Torsor

section Congr

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {G G' : Sheaf J GrpCat.{w}}

/-- The torsor under `G'` with the same sheaf as a `G`-torsor `P`, on which a section `g'` of `G'`
acts through `α.inv g'`.

The body is exposed because the sheaf of `ofIso α P` is, by definition, the sheaf of `P`:
statements about it, such as `ofIso_smul`, use sections of `P`. -/
@[expose]
def ofIso (α : G ≅ G') (P : Torsor G) : Torsor G' where
  sheaf := P.sheaf
  mulAction U := MulAction.compHom _ (α.inv.hom.app U).hom
  map_smul U V f g p := by
    -- Unfold the action `MulAction.compHom`, so that `P.map_smul` applies.
    change P.sheaf.obj.map f (α.inv.hom.app U g • p) = α.inv.hom.app V (G'.obj.map f g) • _
    rw [P.map_smul, NatTrans.naturality_apply]
  coversTop := P.coversTop
  bijective U := by
    let a : G'.obj.obj U ≃ G.obj.obj U :=
      { toFun := α.inv.hom.app U
        invFun := α.hom.hom.app U
        left_inv g := congrArg (fun φ : G' ⟶ G' ↦ φ.hom.app U g) α.inv_hom_id
        right_inv g := congrArg (fun φ : G ⟶ G ↦ φ.hom.app U g) α.hom_inv_id }
    exact (P.bijective U).comp (a.prodCongr (Equiv.refl _)).bijective

@[simp]
lemma ofIso_sheaf (α : G ≅ G') (P : Torsor G) : (ofIso α P).sheaf = P.sheaf :=
  (rfl)

/-- A section `g'` of `G'` acts on `ofIso α P` through `α.inv g'`. -/
lemma ofIso_smul (α : G ≅ G') (P : Torsor G) {U : Cᵒᵖ} (g : G'.obj.obj U)
    (p : (ofIso α P).sheaf.obj.obj U) :
    g • p = α.inv.hom.app U g • (show P.sheaf.obj.obj U from p) :=
  (rfl)

/-- The functor from `G`-torsors to `G'`-torsors given by an isomorphism `α : G ≅ G'`: it keeps the
underlying sheaves and morphisms, and lets `G'` act through `α⁻¹`. The body is exposed so that
`ofIsoFunctor_map_hom` can state that the underlying morphism of sheaves is unchanged. -/
@[expose, simps obj]
def ofIsoFunctor (α : G ≅ G') : Torsor G ⥤ Torsor G' where
  obj := ofIso α
  map f := ⟨f.hom, fun U g p ↦ f.map_smul U (α.inv.hom.app U g) p⟩

@[simp]
lemma ofIsoFunctor_map_hom (α : G ≅ G') {P Q : Torsor G} (f : P ⟶ Q) :
    ((ofIsoFunctor α).map f).hom = f.hom :=
  (rfl)

/-- Changing the group along `α` and then along `α.symm` gives back the action of `G`. -/
lemma ofIso_symm_ofIso_smul (α : G ≅ G') (P : Torsor G) {U : Cᵒᵖ} (g : G.obj.obj U)
    (p : P.sheaf.obj.obj U) :
    (g • (show (ofIso α.symm (ofIso α P)).sheaf.obj.obj U from p)) = g • p := by
  rw [ofIso_smul, ofIso_smul]
  exact congrArg (· • p) (congrArg (fun φ : G ⟶ G ↦ φ.hom.app U g) α.hom_inv_id)

/-- Changing the group along `α` and then back along `α.symm` gives a torsor isomorphic to `P`,
by the identity of the underlying sheaf. -/
def ofIsoSymmOfIsoIso (α : G ≅ G') (P : Torsor G) : ofIso α.symm (ofIso α P) ≅ P :=
  isoMk (Iso.refl P.sheaf) fun _ g p ↦ ofIso_symm_ofIso_smul α P g p

@[simp]
lemma ofIsoSymmOfIsoIso_hom_hom (α : G ≅ G') (P : Torsor G) :
    (ofIsoSymmOfIsoIso α P).hom.hom = 𝟙 P.sheaf :=
  isoMk_hom_hom _ _

@[simp]
lemma ofIsoSymmOfIsoIso_inv_hom (α : G ≅ G') (P : Torsor G) :
    (ofIsoSymmOfIsoIso α P).inv.hom = 𝟙 P.sheaf :=
  isoMk_inv_hom _ _

/-- `ofIsoSymmOfIsoIso α P` is natural in `P`, because its underlying morphisms of sheaves are
identities and the functors `ofIsoFunctor` keep the underlying morphisms. -/
lemma ofIsoSymmOfIsoIso_hom_naturality (α : G ≅ G') {P Q : Torsor G} (f : P ⟶ Q) :
    (ofIsoFunctor α.symm).map ((ofIsoFunctor α).map f) ≫ (ofIsoSymmOfIsoIso α Q).hom =
      (ofIsoSymmOfIsoIso α P).hom ≫ f :=
  isoMk_hom_naturality _ _ _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Change of group along an isomorphism.** An isomorphism `α : G ≅ G'` of sheaves of groups
induces an equivalence between `G`-torsors and `G'`-torsors, which keeps the underlying sheaves
and lets `G'` act through `α⁻¹`.

The body is exposed so that its functor and inverse are `ofIsoFunctor α` and `ofIsoFunctor α.symm`
by definition, as `congr_functor` and `congr_inverse` state: functors built from them, such as the
comparisons of fibres of the stack of torsors, are compared object by object through them. -/
@[expose]
def congr (α : G ≅ G') : Torsor G ≌ Torsor G' :=
  Equivalence.mk (ofIsoFunctor α) (ofIsoFunctor α.symm)
    (NatIso.ofComponents (ofIsoSymmOfIsoIso α) (ofIsoSymmOfIsoIso_hom_naturality α)).symm
    (NatIso.ofComponents (ofIsoSymmOfIsoIso α.symm) (ofIsoSymmOfIsoIso_hom_naturality α.symm))

@[simp]
lemma congr_functor (α : G ≅ G') : (congr α).functor = ofIsoFunctor α :=
  (rfl)

@[simp]
lemma congr_inverse (α : G ≅ G') : (congr α).inverse = ofIsoFunctor α.symm :=
  (rfl)

/-- The functor of `congr α` keeps the underlying morphisms of sheaves. -/
@[simp]
lemma congr_functor_map_hom (α : G ≅ G') {P Q : Torsor G} (f : P ⟶ Q) :
    ((congr α).functor.map f).hom = f.hom :=
  (rfl)

/-- The inverse of `congr α` keeps the underlying morphisms of sheaves. -/
@[simp]
lemma congr_inverse_map_hom (α : G ≅ G') {P Q : Torsor G'} (f : P ⟶ Q) :
    ((congr α).inverse.map f).hom = f.hom :=
  (rfl)

end Congr

section Restrict

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  (e : C ≌ D) (H : Sheaf K GrpCat.{w})

section Continuous

variable [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]

/-- The isomorphism of sheaves of groups on `D` between the restriction of `H` along `e.functor`
and then `e.inverse`, and `H`. It is induced by the counit of `e`. -/
def restrictRestrictIso :
    (e.inverse.sheafPushforwardContinuous GrpCat.{w} K J).obj
      ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H) ≅ H :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight e.op.counitIso H.obj ≪≫ H.obj.leftUnitor)

@[simp]
lemma restrictRestrictIso_hom_hom_app (Y : Dᵒᵖ) :
    (restrictRestrictIso J e H).hom.hom.app Y = H.obj.map (e.counitInv.app Y.unop).op :=
  (rfl)

@[simp]
lemma restrictRestrictIso_inv_hom_app (Y : Dᵒᵖ) :
    (restrictRestrictIso J e H).inv.hom.app Y = H.obj.map (e.counit.app Y.unop).op :=
  (rfl)

end Continuous

section Functor

variable [e.functor.IsContinuous J K] [e.functor.IsCocontinuous J K] {J e H}

/-- The functor of an equivalence of sites that is continuous and cocontinuous gives a dense
subsite: its inverse is cocontinuous, being left adjoint to a continuous functor. -/
private lemma isDenseSubsite_functor : e.functor.IsDenseSubsite J K :=
  have : e.inverse.IsCocontinuous K J :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving K J).2 (.of_isContinuous e.functor J K)
  e.isDenseSubsite_functor_of_isCocontinuous J K

/-- Restriction of torsors along the functor of an equivalence of sites is faithful. -/
instance faithful_restrictFunctor : (restrictFunctor J e.functor H).Faithful where
  map_injective {P Q} f g h := by
    have := isDenseSubsite_functor (J := J) (K := K) (e := e)
    have h' := congrArg Hom.hom h
    simp only [restrictFunctor_map, restrictMap_hom] at h'
    exact hom_ext ((e.functor.sheafPushforwardContinuous (Type w) J K).map_injective h')

/-- A morphism of sheaves between `H`-torsors on `D` is equivariant if it is so over the objects
`e.functor.obj X`, which exhaust `D` up to isomorphism. -/
private lemma map_smul_of_restrict {P Q : Torsor H} (f : P.sheaf ⟶ Q.sheaf)
    (hf : ∀ (X : Cᵒᵖ) (g : H.obj.obj (e.functor.op.obj X))
      (p : P.sheaf.obj.obj (e.functor.op.obj X)), f.hom.app _ (g • p) = g • f.hom.app _ p)
    (Y : Dᵒᵖ) (g : H.obj.obj Y) (p : P.sheaf.obj.obj Y) :
    f.hom.app Y (g • p) = g • f.hom.app Y p := by
  -- Restriction along the isomorphism `e.functor.obj (e.inverse.obj Y) ≅ Y` is injective.
  let c : Y ⟶ e.functor.op.obj (e.inverse.op.obj Y) := (e.counit.app Y.unop).op
  have hc : Function.Injective (Q.sheaf.obj.map c) :=
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (Q.sheaf.obj.map c))).1
  apply hc
  rw [Q.map_smul, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, P.map_smul, hf]

/-- Restriction of torsors along the functor of an equivalence of sites is full. -/
instance full_restrictFunctor : (restrictFunctor J e.functor H).Full where
  map_surjective {P Q} ψ := by
    have := isDenseSubsite_functor (J := J) (K := K) (e := e)
    obtain ⟨f, hf⟩ := (e.functor.sheafPushforwardContinuous (Type w) J K).map_surjective ψ.hom
    refine ⟨⟨f, map_smul_of_restrict (e := e) f fun X g p ↦ ?_⟩,
      hom_ext ((restrictMap_hom J e.functor _).trans hf)⟩
    have h := ψ.map_smul X g p
    rw [← hf] at h
    exact h

end Functor

variable [e.inverse.IsDenseSubsite K J] {J e H}

/-- The torsor on `D` whose restriction along `e.functor` is a given torsor `P'` on `C`: the
restriction of `P'` along `e.inverse`, on which `H` acts through the counit of `e`.

The body is exposed because the sheaf of `restrictInverse P'` is, by definition, the restriction of
the sheaf of `P'` along `e.inverse`: the statements of `restrictInverse_smul` and of the components
of `restrictRestrictInverseIso` rely on it. -/
@[expose]
def restrictInverse (P' : Torsor ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H)) :
    Torsor H :=
  ofIso (restrictRestrictIso J e H) (P'.restrict K e.inverse)

@[simp]
lemma restrictInverse_sheaf
    (P' : Torsor ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H)) :
    (restrictInverse P').sheaf = (e.inverse.sheafPushforwardContinuous (Type w) K J).obj P'.sheaf :=
  (rfl)

/-- A section `g` of `H` acts on `restrictInverse P'` through its image under the counit of `e`,
on the restriction of `P'` along `e.inverse`. -/
lemma restrictInverse_smul
    (P' : Torsor ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H)) {Y : Dᵒᵖ}
    (g : H.obj.obj Y) (p : (restrictInverse P').sheaf.obj.obj Y) :
    g • p = (restrictRestrictIso J e H).inv.hom.app Y g •
      (show (P'.restrict K e.inverse).sheaf.obj.obj Y from p) :=
  (rfl)

/-- A torsor `P'` on `C` is the restriction along `e.functor` of `restrictInverse P'`: the
isomorphism is induced by the unit of `e`. -/
def restrictRestrictInverseIso
    (P' : Torsor ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H)) :
    P' ≅ (restrictInverse P').restrict J e.functor :=
  isoMk (ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦ P'.sheaf.obj.mapIso (e.unitIso.app U.unop).op.symm)
    fun f ↦ by
      -- The restriction maps of the restricted sheaf are those of `P'` along the images of `f`
      -- under `e.functor` and `e.inverse`; state this so that `Functor.map_comp` applies.
      change P'.sheaf.obj.map f ≫ P'.sheaf.obj.map (e.unitInv.app _).op =
        P'.sheaf.obj.map (e.unitInv.app _).op ≫
          P'.sheaf.obj.map (e.inverse.map (e.functor.map f.unop)).op
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact Quiver.Hom.unop_inj (e.unitInv.naturality f.unop).symm)) fun U g p ↦ by
      refine (P'.map_smul (e.unitInv.app U.unop).op g p).trans ?_
      -- The action of `g` on the restriction of `restrictInverse P'` is that of its image under the
      -- counit, which is the image of the inverse of the unit by `e.functor`.
      exact congrArg (· • P'.sheaf.obj.map (e.unitInv.app U.unop).op p)
        (congrArg (fun φ : e.functor.obj (e.inverse.obj (e.functor.obj U.unop)) ⟶
          e.functor.obj U.unop ↦ H.obj.map φ.op g) (e.counit_app_functor U.unop).symm)

/-- Over `U`, the isomorphism `restrictRestrictInverseIso P'` restricts sections of `P'` along the
inverse of the unit of `e`. -/
@[simp]
lemma restrictRestrictInverseIso_hom_hom_app
    (P' : Torsor ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H)) (U : Cᵒᵖ) :
    (restrictRestrictInverseIso P').hom.hom.hom.app U =
      P'.sheaf.obj.map (e.unitInv.app U.unop).op :=
  -- `isoMk` is not exposed: go through its underlying isomorphism of sheaves.
  (congrArg (fun φ : P'.sheaf ⟶ ((restrictInverse P').restrict J e.functor).sheaf ↦ φ.hom.app U)
    (isoMk_hom_hom _ _)).trans (rfl)

/-- Over `U`, the inverse of `restrictRestrictInverseIso P'` restricts sections of `P'` along the
unit of `e`. -/
@[simp]
lemma restrictRestrictInverseIso_inv_hom_app
    (P' : Torsor ((e.functor.sheafPushforwardContinuous GrpCat.{w} J K).obj H)) (U : Cᵒᵖ) :
    (restrictRestrictInverseIso P').inv.hom.hom.app U = P'.sheaf.obj.map (e.unit.app U.unop).op :=
  (congrArg (fun φ : ((restrictInverse P').restrict J e.functor).sheaf ⟶ P'.sheaf ↦ φ.hom.app U)
    (isoMk_inv_hom _ _)).trans (rfl)

/-- Restriction of torsors along the functor of an equivalence of sites is essentially
surjective: a torsor `P'` on `C` is the restriction of `restrictInverse P'`. -/
instance essSurj_restrictFunctor : (restrictFunctor J e.functor H).EssSurj where
  mem_essImage P' := ⟨restrictInverse P', ⟨(restrictRestrictInverseIso P').symm⟩⟩

/-- **Restriction of torsors along an equivalence of sites** is an equivalence of categories. -/
instance isEquivalence_restrictFunctor : (restrictFunctor J e.functor H).IsEquivalence where

/-- Restriction of torsors along the inverse of an equivalence of sites is an equivalence of
categories: this is `isEquivalence_restrictFunctor` for the inverse equivalence `e.symm`, whose
inverse `e.functor` gives a dense subsite. -/
instance isEquivalence_restrictFunctor_inverse (H' : Sheaf J GrpCat.{w}) :
    (restrictFunctor K e.inverse H').IsEquivalence :=
  letI : e.symm.inverse.IsDenseSubsite J K := inferInstanceAs (e.functor.IsDenseSubsite J K)
  isEquivalence_restrictFunctor (J := K) (K := J) (e := e.symm) (H := H')

end Restrict

end CategoryTheory.Sheaf.Torsor
