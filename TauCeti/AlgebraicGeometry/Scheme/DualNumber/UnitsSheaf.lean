/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.Sections
public import TauCeti.AlgebraicGeometry.Scheme.RegularUnits
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.CategoryTheory.Sites.TopologicalBasis
import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Sections

import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Pushforward of units on a trivial first-order thickening

The pushforward of the unit sheaf splits into the original unit sheaf and the
additive structure sheaf. The affine-open splittings extend to the whole Zariski
site, and the kernel of reduction on the cohomology of the pushed-forward unit
sheaf is the cohomology of the additive structure sheaf.
The additive projection `infinitesimalUnitsProjection` and scalar reduction
`dualNumberUnitsReductionToGrp` are morphisms of sheaves of groups. Their actions on sections
follow from `CategoryTheory.abelianSheafToGrpSheafPushforwardMap_app`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TrivSqZeroExt DualNumber
  MonoidalCategory CartesianMonoidalCategory

universe u

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

namespace AlgebraicGeometry.Scheme

/-- The sectionwise product of the presheaf of units and the additive structure presheaf. -/
abbrev unitsAndAdditiveStructurePresheaf (X : Scheme.{u}) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (X.regularUnitSheaf).obj ⊗ (X.additiveStructureSheaf).obj

/-- The sections over an open are the product of its units, written additively,
and its additive ring of sections. -/
def unitsAndAdditiveStructurePresheafObjAddEquiv (X : Scheme.{u}) (U : X.Opensᵒᵖ) :
    (unitsAndAdditiveStructurePresheaf X).obj U ≃+
      Additive (Γ(X, U.unop))ˣ × Γ(X, U.unop) :=
  -- The presheaf tensor is pointwise, and the cartesian tensor of additive groups is `Prod`.
  AddEquiv.refl _

/-- The unit coordinate of the sectionwise equivalence is the first presheaf projection. -/
theorem unitsAndAdditiveStructurePresheafObjAddEquiv_fst (X : Scheme.{u}) (U : X.Opensᵒᵖ)
    (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).1 =
      (fst X.regularUnitSheaf.obj X.additiveStructureSheaf.obj).app U s := (rfl)

/-- The additive coordinate of the sectionwise equivalence is the second presheaf projection. -/
theorem unitsAndAdditiveStructurePresheafObjAddEquiv_snd (X : Scheme.{u}) (U : X.Opensᵒᵖ)
    (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).2 =
      (snd X.regularUnitSheaf.obj X.additiveStructureSheaf.obj).app U s := (rfl)

/-- The inverse sectionwise equivalence pairs the two coordinates by the product lift. -/
theorem unitsAndAdditiveStructurePresheafObjAddEquiv_symm_apply
    (X : Scheme.{u}) (U : X.Opensᵒᵖ) (p : Additive (Γ(X, U.unop))ˣ × Γ(X, U.unop)) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X U).symm p =
      (lift (X := X.regularUnitSheaf.obj.obj U) (Y := X.additiveStructureSheaf.obj.obj U)
        (AddCommGrpCat.ofHom (AddMonoidHom.fst _ _))
        (AddCommGrpCat.ofHom (AddMonoidHom.snd _ _))) p := by
  -- The chosen product lift in `AddCommGrpCat` pairs the two additive homomorphisms.
  cases p
  rfl

/-- Restriction applies the section ring homomorphism on each coordinate. -/
theorem unitsAndAdditiveStructurePresheaf_map (X : Scheme.{u}) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    unitsAndAdditiveStructurePresheafObjAddEquiv X V
        ((unitsAndAdditiveStructurePresheaf X).map i s) =
      (Additive.ofMul (Units.map (X.presheaf.map i).hom.toMonoidHom
        (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).1.toMul),
        (X.presheaf.map i) (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).2) :=
  -- The pointwise cartesian tensor maps a restriction by the product of the two restrictions.
  (rfl)

/-- The first coordinate restricts by the induced map on units. -/
@[simp↓]
theorem unitsAndAdditiveStructurePresheaf_map_fst (X : Scheme.{u}) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X V
        ((unitsAndAdditiveStructurePresheaf X).map i s)).1 =
      Additive.ofMul (Units.map (X.presheaf.map i).hom.toMonoidHom
        (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).1.toMul) :=
  congrArg Prod.fst (unitsAndAdditiveStructurePresheaf_map X i s)

/-- The second coordinate restricts by the map on additive sections. -/
@[simp↓]
theorem unitsAndAdditiveStructurePresheaf_map_snd (X : Scheme.{u}) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (s : (unitsAndAdditiveStructurePresheaf X).obj U) :
    (unitsAndAdditiveStructurePresheafObjAddEquiv X V
        ((unitsAndAdditiveStructurePresheaf X).map i s)).2 =
      (X.presheaf.map i) (unitsAndAdditiveStructurePresheafObjAddEquiv X U s).2 :=
  congrArg Prod.snd (unitsAndAdditiveStructurePresheaf_map X i s)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))

private def dualNumberSectionUnitsAddEquiv (U : X.Opens) (hU : IsAffineOpen U) :
    Additive (Γ(Y, g ⁻¹ᵁ U))ˣ ≃+ Additive (Γ(X, U))ˣ × Γ(X, U) :=
  (dualNumberSectionUnitsMulEquiv H hU.isCompact hU.isQuasiSeparated).toAdditive.trans
    ((AddEquiv.prodAdditive _ _).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.additiveMultiplicative Γ(X, U))))

@[simp]
private theorem dualNumberSectionUnitsAddEquiv_apply (U : X.Opens) (hU : IsAffineOpen U)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dualNumberSectionUnitsAddEquiv H U hU v =
      (Additive.ofMul (dualNumberSectionUnitsMulEquiv H hU.isCompact hU.isQuasiSeparated v.toMul).1,
        (dualNumberSectionUnitsMulEquiv H hU.isCompact hU.isQuasiSeparated v.toMul).2.toAdd) := by
  simp [dualNumberSectionUnitsAddEquiv, AddEquiv.prodCongr]

private abbrev thickeningUnits (g : Y ⟶ X) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
    ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)

private def affineUnitsPresheafIso :
    (inducedFunctor (Subtype.val : X.affineOpens → X.Opens)).op ⋙ (thickeningUnits g).obj ≅
      (inducedFunctor (Subtype.val : X.affineOpens → X.Opens)).op ⋙
        X.unitsAndAdditiveStructurePresheaf :=
  NatIso.ofComponents (fun U ↦
    ((dualNumberSectionUnitsAddEquiv H U.unop.val U.unop.property).trans
      (X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.unop.val)).symm).toAddCommGrpIso)
    (fun {U V} i ↦ by
      ext v
      let j : V.unop.val ⟶ U.unop.val :=
        (inducedFunctor (Subtype.val : X.affineOpens → X.Opens)).map i.unop
      have hU : IsAffineOpen U.unop.val := U.unop.property
      have hV : IsAffineOpen V.unop.val := V.unop.property
      let a : Additive (Γ(Y, g ⁻¹ᵁ U.unop.val))ˣ := v
      let r := Y.presheaf.map ((Opens.map g.base).map j).op
      let b : Additive (Γ(Y, g ⁻¹ᵁ V.unop.val))ˣ := CommRingCat.additiveUnits.map r a
      have hb : b.toMul = Units.map r.hom.toMonoidHom a.toMul :=
        CommRingCat.additiveUnits_map_apply r a
      let s : (X.unitsAndAdditiveStructurePresheaf).obj (op U.unop.val) :=
        (X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.unop.val)).symm
          (dualNumberSectionUnitsAddEquiv H U.unop.val hU a)
      -- Pushforward restricts along the preimage inclusion on the source.
      change (X.unitsAndAdditiveStructurePresheafObjAddEquiv (op V.unop.val)).symm
          (dualNumberSectionUnitsAddEquiv H V.unop.val hV b) =
        (X.unitsAndAdditiveStructurePresheaf).map j.op s
      apply (X.unitsAndAdditiveStructurePresheafObjAddEquiv (op V.unop.val)).injective
      rw [AddEquiv.apply_symm_apply, X.unitsAndAdditiveStructurePresheaf_map j.op s,
        dualNumberSectionUnitsAddEquiv_apply H _ hV b]
      dsimp only [s]
      rw [AddEquiv.apply_symm_apply,
        dualNumberSectionUnitsAddEquiv_apply H _ hU a, hb]
      exact congrArg (fun p ↦ (Additive.ofMul p.1, p.2.toAdd))
        (dualNumberSectionUnitsMulEquiv_naturality H hU.isCompact hU.isQuasiSeparated
          j hV.isCompact hV.isQuasiSeparated a.toMul))

private def dualNumberUnitsTensorSheafIso :
    thickeningUnits g ≅ X.regularUnitSheaf ⊗ X.additiveStructureSheaf := by
  letI := TauCeti.TopologicalSpace.Opens.coverDense_inducedFunctor_subtypeVal X.isBasis_affineOpens
  exact Functor.IsCoverDense.sheafIso (affineUnitsPresheafIso H)

/-- The sectionwise unit splittings on affine opens extend to a presheaf
isomorphism on every open. -/
private def dualNumberUnitsPresheafIso :
    (TopCat.Presheaf.pushforward AddCommGrpCat g.base).obj
      (Y.presheaf ⋙ CommRingCat.additiveUnits) ≅ X.unitsAndAdditiveStructurePresheaf :=
  (sheafToPresheaf _ _).mapIso (dualNumberUnitsTensorSheafIso H)

private theorem dualNumberUnitsPresheafIso_hom_app_eq (U : X.affineOpens) :
    (dualNumberUnitsPresheafIso H).hom.app (op U.val) =
      ((dualNumberSectionUnitsAddEquiv H U.val U.property).trans
        (X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.val)).symm).toAddCommGrpIso.hom := by
  let := TauCeti.TopologicalSpace.Opens.coverDense_inducedFunctor_subtypeVal X.isBasis_affineOpens
  rw [dualNumberUnitsPresheafIso, Functor.mapIso_hom]
  -- The restriction along the induced functor has the affine splitting component at `U`.
  exact congr_app (Functor.IsCoverDense.sheafHom_restrict_eq
    (ℱ' := X.regularUnitSheaf ⊗ X.additiveStructureSheaf)
    (affineUnitsPresheafIso H).hom) (op U)

/-- On an affine open the presheaf isomorphism is the sectionwise unit splitting. -/
private theorem dualNumberUnitsPresheafIso_hom_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.val)
        ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v) =
      (Additive.ofMul
        (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
          v.toMul).1,
        (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
          v.toMul).2.toAdd) := by
  rw [dualNumberUnitsPresheafIso_hom_app_eq]
  -- Evaluate the additive equivalence used for the affine component.
  change X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.val)
      ((X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.val)).symm
        (dualNumberSectionUnitsAddEquiv H U.val U.property v)) = _
  rw [AddEquiv.apply_symm_apply]
  exact dualNumberSectionUnitsAddEquiv_apply H U.val U.property v

/-- The units on a trivial first-order thickening split as a product of sheaves on
the original scheme. The factors are regular units and the additive structure sheaf. -/
def dualNumberUnitsSheafIso :
    (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf) ≅
      X.regularUnitSheaf ⨯ X.additiveStructureSheaf :=
  dualNumberUnitsTensorSheafIso H ≪≫
    (tensorLeftIsoProd (X.regularUnitSheaf)).app (X.additiveStructureSheaf)

private theorem dualNumberUnitsSheafIso_hom_fst :
    (dualNumberUnitsSheafIso H).hom ≫ prod.fst =
      (dualNumberUnitsTensorSheafIso H).hom ≫
        fst (X.regularUnitSheaf) (X.additiveStructureSheaf) := by
  rw [dualNumberUnitsSheafIso, Iso.trans_hom, Category.assoc]
  exact congrArg ((dualNumberUnitsTensorSheafIso H).hom ≫ ·)
    (IsLimit.conePointUniqueUpToIso_hom_comp (tensorProductIsBinaryProduct _ _)
      (limit.isLimit _) ⟨.left⟩)

private theorem dualNumberUnitsSheafIso_hom_snd :
    (dualNumberUnitsSheafIso H).hom ≫ prod.snd =
      (dualNumberUnitsTensorSheafIso H).hom ≫
        snd (X.regularUnitSheaf) (X.additiveStructureSheaf) := by
  rw [dualNumberUnitsSheafIso, Iso.trans_hom, Category.assoc]
  exact congrArg ((dualNumberUnitsTensorSheafIso H).hom ≫ ·)
    (IsLimit.conePointUniqueUpToIso_hom_comp (tensorProductIsBinaryProduct _ _)
      (limit.isLimit _) ⟨.right⟩)

/-- On an affine open the first sheaf projection is the scalar unit of the unit splitting. -/
@[simp↓]
theorem dualNumberUnitsSheafIso_hom_fst_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.fst).hom.app (op U.val) v =
      Additive.ofMul (dualNumberSectionUnitsMulEquiv H U.property.isCompact
        U.property.isQuasiSeparated v.toMul).1 := by
  rw [dualNumberUnitsSheafIso_hom_fst]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Sheaf.cartesianMonoidalCategoryFst_hom,
    NatTrans.comp_app]
  have h := congrArg Prod.fst (dualNumberUnitsPresheafIso_hom_app H U v)
  rw [X.unitsAndAdditiveStructurePresheafObjAddEquiv_fst] at h
  exact h

/-- On an affine open the second sheaf projection is the additive coordinate of the unit
splitting. -/
@[simp↓]
theorem dualNumberUnitsSheafIso_hom_snd_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U.val) v =
      (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
        v.toMul).2.toAdd := by
  rw [dualNumberUnitsSheafIso_hom_snd]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Sheaf.cartesianMonoidalCategorySnd_hom,
    NatTrans.comp_app]
  have h := congrArg Prod.snd (dualNumberUnitsPresheafIso_hom_app H U v)
  rw [X.unitsAndAdditiveStructurePresheafObjAddEquiv_snd] at h
  exact h

/-- On a quasi-compact, quasi-separated open, the second sheaf projection is the additive
coordinate of the sectionwise unit splitting. -/
theorem dualNumberUnitsSheafIso_hom_snd_app_of_isCompact_of_isQuasiSeparated
    (U : X.Opens) (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U) v =
      (dualNumberSectionUnitsMulEquiv H hU hU' v.toMul).2.toAdd := by
  let ψ := ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom
  let s : Γ(X, U) := ψ.app (op U) v
  let t : Γ(X, U) := (dualNumberSectionUnitsMulEquiv H hU hU' v.toMul).2.toAdd
  -- Regard both additive sections as sections of the structure sheaf module.
  change s = t
  apply Scheme.Modules.sections_ext_of_isAffineOpen (M := Scheme.Modules.unit X) (V := U)
  intro V hV hVU
  let i : V ⟶ U := homOfLE hVU
  rw [Scheme.Modules.presheaf_unit_map_apply i s, Scheme.Modules.presheaf_unit_map_apply i t]
  let w := Units.map (Y.presheaf.map ((Opens.map g.base).map i).op).hom.toMonoidHom v.toMul
  have hψ : X.additiveStructureSheaf.obj.map i.op (ψ.app (op U) v) =
      ψ.app (op V) ((thickeningUnits g).obj.map i.op v) :=
    (ConcreteCategory.congr_hom (ψ.naturality i.op) v).symm
  have hu : (thickeningUnits g).obj.map i.op v = Additive.ofMul w :=
    Sheaf.additiveUnitsFunctor_obj_map_apply (Opens.grothendieckTopology Y) Y.sheaf
      ((Opens.map g.base).map i).op v
  have ha : X.additiveStructureSheaf.obj.map i.op (ψ.app (op U) v) =
      X.presheaf.map i.op (ψ.app (op U) v) :=
    Scheme.Modules.presheaf_unit_map_apply i _
  rw [ha, hu] at hψ
  exact hψ.trans ((dualNumberUnitsSheafIso_hom_snd_app H ⟨V, hV⟩ (.ofMul w)).trans
    (congrArg (fun p ↦ p.2.toAdd)
      (dualNumberSectionUnitsMulEquiv_naturality H hU hU' i
        hV.isCompact hV.isQuasiSeparated v.toMul)))

/-- For a unit relating two first-order local equations on a quasi-compact,
quasi-separated open, the infinitesimal projection
of the sheaf of units satisfies the difference identity after clearing denominators. -/
theorem dualNumberUnitsSheafIso_hom_snd_app_of_mul_eq
    (U : X.Opens) (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    {a b s t : Γ(X, U)} (v : (Γ(Y, g ⁻¹ᵁ U))ˣ)
    (hv : (v : Γ(Y, g ⁻¹ᵁ U)) *
      (dualNumberSectionsEquiv H hU hU').symm
        (inl t - inr a) =
      (dualNumberSectionsEquiv H hU hU').symm
        (inl s - inr b)) :
    -- The additive structure sheaf has the same section type as the section ring.
    s * t * (show Γ(X, U) from
      ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U)
        (Additive.ofMul v)) = a * s - b * t := by
  let e := dualNumberSectionsEquiv H hU hU'
  have hw : (Units.mapEquiv e.toMulEquiv v : DualNumber Γ(X, U)) *
      (inl t - inr a) = inl s - inr b := by
    simpa [e, map_mul] using congrArg e hv
  refine (congrArg (fun c : Γ(X, U) ↦ s * t * c)
    (dualNumberUnitsSheafIso_hom_snd_app_of_isCompact_of_isQuasiSeparated H U hU hU'
      (Additive.ofMul v))).trans ?_
  rw [toMul_ofMul, dualNumberSectionUnitsMulEquiv_snd, toAdd_ofAdd]
  have h := (Units.mapEquiv e.toMulEquiv v).dualNumber_snd_mul_fst_inv_of_mul_eq hw
  have hcoe (z : (Γ(Y, g ⁻¹ᵁ U))ˣ) :
      (Units.mapEquiv e.toMulEquiv z : DualNumber Γ(X, U)) = e z :=
    Units.coe_mapEquiv e.toMulEquiv z
  rw [← map_inv, hcoe, hcoe] at h
  exact h

/-- The additive projection of the split unit sheaf, viewed as a map of sheaves of groups. -/
def infinitesimalUnitsProjection :
    ((Opens.map g.base).sheafPushforwardContinuous GrpCat
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
      ((abelianSheafToGrpSheaf (Opens.grothendieckTopology Y)).obj Y.regularUnitSheaf) ⟶
    (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj X.additiveStructureSheaf :=
  abelianSheafToGrpSheafPushforwardMap (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base) ((dualNumberUnitsSheafIso H).hom ≫ prod.snd)

/-- The infinitesimal projection is the additive factor of the splitting in group notation. -/
theorem infinitesimalUnitsProjection_def :
    infinitesimalUnitsProjection H = abelianSheafToGrpSheafPushforwardMap
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) (Opens.map g.base)
      ((dualNumberUnitsSheafIso H).hom ≫ prod.snd) := (rfl)

/-- The infinitesimal projection on sections applies the additive factor of the splitting. -/
@[simp]
theorem infinitesimalUnitsProjection_app (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj]
      ((infinitesimalUnitsProjection H).hom.app (op U)).hom
        (abelianSheafToGrpSheafObjEquiv Y.regularUnitSheaf (op (g ⁻¹ᵁ U)) (.ofAdd v)) =
      abelianSheafToGrpSheafObjEquiv X.additiveStructureSheaf (op U)
        (.ofAdd (((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U) v)) := by
  rw [infinitesimalUnitsProjection_def]
  exact abelianSheafToGrpSheafPushforwardMap_app (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base)
    ((dualNumberUnitsSheafIso H).hom ≫ prod.snd) (op U) v

/-- Reduction of units of the thickening to the scalar units on the original scheme. -/
def dualNumberUnitsSheafReduction :
    (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf) ⟶
      X.regularUnitSheaf :=
  (dualNumberUnitsSheafIso H).hom ≫ prod.fst

/-- Reduction is projection onto the scalar factor of the split sheaf of units. -/
theorem dualNumberUnitsSheafReduction_def :
    dualNumberUnitsSheafReduction H = (dualNumberUnitsSheafIso H).hom ≫ prod.fst :=
  (rfl)

/-- Scalar reduction of the units of a dual-number thickening, as a map of group sheaves. -/
def dualNumberUnitsReductionToGrp :
    ((Opens.map g.base).sheafPushforwardContinuous GrpCat (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).obj
        ((abelianSheafToGrpSheaf (Opens.grothendieckTopology Y)).obj Y.regularUnitSheaf) ⟶
      (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj X.regularUnitSheaf :=
  abelianSheafToGrpSheafPushforwardMap (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base) (dualNumberUnitsSheafReduction H)

/-- The group-valued scalar reduction is the unit sheaf reduction in multiplicative notation. -/
theorem dualNumberUnitsReductionToGrp_def :
    dualNumberUnitsReductionToGrp H = abelianSheafToGrpSheafPushforwardMap
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) (Opens.map g.base)
      (dualNumberUnitsSheafReduction H) := (rfl)

/-- On sections, the group-valued scalar reduction applies the reduction of units. -/
@[simp]
theorem dualNumberUnitsReductionToGrp_app (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj]
      ((dualNumberUnitsReductionToGrp H).hom.app (op U)).hom
        (abelianSheafToGrpSheafObjEquiv Y.regularUnitSheaf (op (g ⁻¹ᵁ U)) (.ofAdd v)) =
      abelianSheafToGrpSheafObjEquiv X.regularUnitSheaf (op U)
        (.ofAdd ((dualNumberUnitsSheafReduction H).hom.app (op U) v)) := by
  rw [dualNumberUnitsReductionToGrp_def]
  exact abelianSheafToGrpSheafPushforwardMap_app (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base) (dualNumberUnitsSheafReduction H) (op U) v

/-- The scalar reduction of the unit sheaf is restriction along the zero section. -/
theorem dualNumberUnitsSheafReduction_eq_unitsSectionRestriction
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R))) :
    dualNumberUnitsSheafReduction H = i.unitsSectionRestriction hi := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ (X.regularUnitSheaf) X.isBasis_range_affineOpens
  intro V
  ext a
  have hV : IsAffineOpen V.val := V.property
  let v : Additive (Γ(Y, g ⁻¹ᵁ V.val))ˣ := a
  refine (dualNumberUnitsSheafIso_hom_fst_app H V v).trans
    ((Additive.toMul.injective (dualNumberSectionUnitsMulEquiv_fst_eq_sectionRestriction H
      hV.isCompact hV.isQuasiSeparated i hi hi' v.toMul)).trans ?_)
  exact (i.unitsSectionRestriction_app hi V.val v).symm

/-- On sections, reduction of the unit sheaf is pullback by the zero section. -/
theorem dualNumberUnitsSheafReduction_app
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberUnitsSheafReduction H).hom.app (op U) v =
      Additive.ofMul (Units.map ((i.sectionRestriction hi).app (op U)).hom.toMonoidHom
        v.toMul) := by
  rw [dualNumberUnitsSheafReduction_eq_unitsSectionRestriction H i hi hi']
  exact i.unitsSectionRestriction_app hi U v

/-- The cohomology of the units of the thickening, pushed to the original space,
splits into the cohomology of the original units and of the additive structure sheaf. -/
def dualNumberUnitsCohomologyAddEquiv (n : ℕ) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)).H n ≃+
      (X.regularUnitSheaf).H n × (X.additiveStructureSheaf).H n :=
  ((Sheaf.functorH (Opens.grothendieckTopology X) n).mapIso
    (dualNumberUnitsTensorSheafIso H) ≪≫
    prodComparisonIso (Sheaf.functorH (Opens.grothendieckTopology X) n) (X.regularUnitSheaf)
      (X.additiveStructureSheaf)).addCommGroupIsoToAddEquiv

/-- The scalar component on cohomology is induced by the reduction morphism of the unit sheaf. -/
@[simp]
theorem dualNumberUnitsCohomologyAddEquiv_fst (n : ℕ)
    (v : ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)).H n) :
    (dualNumberUnitsCohomologyAddEquiv H n v).1 =
      Sheaf.H.map (dualNumberUnitsSheafReduction H) n v := by
  let F := Sheaf.functorH (Opens.grothendieckTopology X) n
  rw [dualNumberUnitsSheafReduction_def, dualNumberUnitsSheafIso_hom_fst]
  -- Evaluate the composite before taking the first coordinate of the product.
  change ((F.map (dualNumberUnitsTensorSheafIso H).hom ≫
    prodComparison F (X.regularUnitSheaf) (X.additiveStructureSheaf)) ≫ fst _ _) v = _
  rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← F.map_comp]
  dsimp only [F]
  rw [Sheaf.functorH_map]
  exact AddCommGrpCat.ofHom_apply _ _

/-- The additive component on cohomology is induced by the second projection of the
unit-sheaf splitting. -/
@[simp]
theorem dualNumberUnitsCohomologyAddEquiv_snd (n : ℕ)
    (v : ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)).H n) :
    (dualNumberUnitsCohomologyAddEquiv H n v).2 =
      Sheaf.H.map ((dualNumberUnitsSheafIso H).hom ≫ prod.snd) n v := by
  let F := Sheaf.functorH (Opens.grothendieckTopology X) n
  rw [dualNumberUnitsSheafIso_hom_snd]
  -- Evaluate the composite before taking the second coordinate of the product.
  change ((F.map (dualNumberUnitsTensorSheafIso H).hom ≫
    prodComparison F (X.regularUnitSheaf) (X.additiveStructureSheaf)) ≫ snd _ _) v = _
  rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← F.map_comp]
  dsimp only [F]
  rw [Sheaf.functorH_map]
  exact AddCommGrpCat.ofHom_apply _ _

private theorem dualNumberUnitsCohomologyReduction_eq_fst (n : ℕ) :
    Sheaf.H.map (dualNumberUnitsSheafReduction H) n =
      (AddMonoidHom.fst _ _).comp
        ((dualNumberUnitsCohomologyAddEquiv H n) :
          (thickeningUnits g).H n →+
            (X.regularUnitSheaf).H n × (X.additiveStructureSheaf).H n) := by
  ext v
  exact (dualNumberUnitsCohomologyAddEquiv_fst H n v).symm

/-- The kernel of reduction on cohomology identifies with cohomology of the additive
structure sheaf of the original scheme. -/
def dualNumberUnitsCohomologyReductionKerAddEquiv (n : ℕ) :
    (Sheaf.H.map (dualNumberUnitsSheafReduction H) n).ker ≃+
      (X.additiveStructureSheaf).H n :=
  (dualNumberUnitsCohomologyAddEquiv H n).kerFstEquivSnd
    (dualNumberUnitsCohomologyReduction_eq_fst H n)

/-- The kernel equivalence extracts the additive coordinate. -/
@[simp]
theorem dualNumberUnitsCohomologyReductionKerAddEquiv_apply (n : ℕ)
    (x : (Sheaf.H.map (dualNumberUnitsSheafReduction H) n).ker) :
    dualNumberUnitsCohomologyReductionKerAddEquiv H n x =
      (dualNumberUnitsCohomologyAddEquiv H n x).2 :=
  AddEquiv.kerFstEquivSnd_apply (dualNumberUnitsCohomologyAddEquiv H n)
    (dualNumberUnitsCohomologyReduction_eq_fst H n) x

/-- The inverse kernel equivalence inserts zero in the scalar coordinate. -/
@[simp]
theorem dualNumberUnitsCohomologyReductionKerAddEquiv_symm_apply_coe (n : ℕ)
    (y : (X.additiveStructureSheaf).H n) :
    ((dualNumberUnitsCohomologyReductionKerAddEquiv H n).symm y).val =
      (dualNumberUnitsCohomologyAddEquiv H n).symm (0, y) :=
  AddEquiv.coe_kerFstEquivSnd_symm_apply (dualNumberUnitsCohomologyAddEquiv H n)
    (dualNumberUnitsCohomologyReduction_eq_fst H n) y

end TauCeti.AlgebraicGeometry
