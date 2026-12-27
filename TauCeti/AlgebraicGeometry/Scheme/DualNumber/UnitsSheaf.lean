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
import TauCeti.Algebra.Group.Subgroup.Prod

/-!
# Pushforward of units on a trivial first-order thickening

The pushforward of the unit sheaf splits into the original unit sheaf and the
additive structure sheaf. The splittings on sections are natural on the whole Zariski
site, and the kernel of reduction on the cohomology of the pushed-forward unit
sheaf is the cohomology of the additive structure sheaf.
The additive projection `infinitesimalUnitsProjection` is a morphism of sheaves of groups.
Its defining composite is `infinitesimalUnitsProjection_def`, and its value on sections is
`infinitesimalUnitsProjection_app`.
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

private def dualNumberSectionUnitsAddEquiv (U : X.Opens) :
    Additive (Γ(Y, g ⁻¹ᵁ U))ˣ ≃+ Additive (Γ(X, U))ˣ × Γ(X, U) :=
  (dualNumberSectionUnitsMulEquiv H U).toAdditive.trans
    ((AddEquiv.prodAdditive _ _).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.additiveMultiplicative Γ(X, U))))

@[simp]
private theorem dualNumberSectionUnitsAddEquiv_apply (U : X.Opens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dualNumberSectionUnitsAddEquiv H U v =
      (Additive.ofMul (dualNumberSectionUnitsMulEquiv H U v.toMul).1,
        (dualNumberSectionUnitsMulEquiv H U v.toMul).2.toAdd) := by
  simp [dualNumberSectionUnitsAddEquiv, AddEquiv.prodCongr]

private abbrev thickeningUnits (g : Y ⟶ X) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
    ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)

private def dualNumberUnitsPresheafIso :
    (thickeningUnits g).obj ≅ X.unitsAndAdditiveStructurePresheaf :=
  NatIso.ofComponents (fun U ↦ ((dualNumberSectionUnitsAddEquiv H U.unop).trans
    (X.unitsAndAdditiveStructurePresheafObjAddEquiv U).symm).toAddCommGrpIso) fun {U V} i ↦ by
    ext (v : Additive (Γ(Y, g ⁻¹ᵁ U.unop))ˣ)
    let e := X.unitsAndAdditiveStructurePresheafObjAddEquiv
    apply (e V).injective
    have hv := congrArg (dualNumberSectionUnitsAddEquiv H V.unop)
      (Sheaf.additiveUnitsFunctor_obj_map_apply _ Y.sheaf ((Opens.map g.base).map i.unop).op v)
    have hs := X.unitsAndAdditiveStructurePresheaf_map i
      ((e U).symm (dualNumberSectionUnitsAddEquiv H U.unop v))
    rw [(e U).apply_symm_apply] at hs
    -- The component at `U` is the additive splitting followed by the inverse of `e U`.
    refine ((e V).apply_symm_apply _).trans (hv.trans (.trans ?_ hs.symm))
    simp only [dualNumberSectionUnitsAddEquiv_apply, toMul_ofMul]
    -- The presheaf underlying `Y.sheaf` is by definition `Y.presheaf`.
    exact congrArg (fun p ↦ (Additive.ofMul p.1, p.2.toAdd))
      (dualNumberSectionUnitsMulEquiv_naturality H i.unop v.toMul)

private def dualNumberUnitsTensorSheafIso :
    thickeningUnits g ≅ X.regularUnitSheaf ⊗ X.additiveStructureSheaf :=
  ObjectProperty.isoMk _ (dualNumberUnitsPresheafIso H)

/-- On sections the sheaf isomorphism is the sectionwise unit splitting. -/
private theorem dualNumberUnitsTensorSheafIso_hom_app (U : X.Opens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) : X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U)
        ((dualNumberUnitsTensorSheafIso H).hom.hom.app (op U) v) =
      (Additive.ofMul (dualNumberSectionUnitsMulEquiv H U v.toMul).1,
        (dualNumberSectionUnitsMulEquiv H U v.toMul).2.toAdd) := by
  rw [dualNumberUnitsTensorSheafIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  -- The component at `U` is the additive splitting followed by the inverse of this equivalence.
  exact (AddEquiv.apply_symm_apply _ _).trans (dualNumberSectionUnitsAddEquiv_apply H U v)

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

/-- On every open the first sheaf projection is the scalar unit of the unit splitting. -/
@[simp↓]
theorem dualNumberUnitsSheafIso_hom_fst_app (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.fst).hom.app (op U) v =
      Additive.ofMul (dualNumberSectionUnitsMulEquiv H U v.toMul).1 := by
  rw [dualNumberUnitsSheafIso_hom_fst]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Sheaf.cartesianMonoidalCategoryFst_hom,
    NatTrans.comp_app]
  have h := congrArg Prod.fst (dualNumberUnitsTensorSheafIso_hom_app H U v)
  rw [X.unitsAndAdditiveStructurePresheafObjAddEquiv_fst] at h
  exact h

/-- On every open the second sheaf projection is the additive coordinate of the unit
splitting. -/
@[simp↓]
theorem dualNumberUnitsSheafIso_hom_snd_app (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U) v =
      (dualNumberSectionUnitsMulEquiv H U v.toMul).2.toAdd := by
  rw [dualNumberUnitsSheafIso_hom_snd]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Sheaf.cartesianMonoidalCategorySnd_hom,
    NatTrans.comp_app]
  have h := congrArg Prod.snd (dualNumberUnitsTensorSheafIso_hom_app H U v)
  rw [X.unitsAndAdditiveStructurePresheafObjAddEquiv_snd] at h
  exact h

/-- For a unit relating two first-order local equations on an open, the infinitesimal projection
of the sheaf of units satisfies the difference identity after clearing denominators. -/
theorem dualNumberUnitsSheafIso_hom_snd_app_of_mul_eq (U : X.Opens)
    {a b s t : Γ(X, U)} (v : (Γ(Y, g ⁻¹ᵁ U))ˣ)
    (hv : (v : Γ(Y, g ⁻¹ᵁ U)) *
      (dualNumberSectionsEquiv H U).symm
        (inl t - inr a) =
      (dualNumberSectionsEquiv H U).symm
        (inl s - inr b)) :
    -- The additive structure sheaf has the same section type as the section ring.
    s * t * (show Γ(X, U) from
      ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U)
        (Additive.ofMul v)) = a * s - b * t := by
  let e := dualNumberSectionsEquiv H U
  have hw : (Units.mapEquiv e.toMulEquiv v : DualNumber Γ(X, U)) *
      (inl t - inr a) = inl s - inr b := by
    simpa [e, map_mul] using congrArg e hv
  refine (congrArg (fun c : Γ(X, U) ↦ s * t * c)
    (dualNumberUnitsSheafIso_hom_snd_app H U (Additive.ofMul v))).trans ?_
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
  (abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base)).inv.app Y.regularUnitSheaf ≫
    (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).map
      ((dualNumberUnitsSheafIso H).hom ≫ prod.snd)

/-- The additive projection is the inverse pushforward comparison followed by the
additive component of the unit splitting mapped to group sheaves. -/
theorem infinitesimalUnitsProjection_def :
    infinitesimalUnitsProjection H =
      (abelianSheafToGrpSheafPushforwardIso (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology Y) (Opens.map g.base)).inv.app Y.regularUnitSheaf ≫
      (abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).map
        ((dualNumberUnitsSheafIso H).hom ≫ prod.snd) :=
  (rfl)

/-- On sections, the projection is the additive component of the split unit sheaf. -/
@[simp]
theorem infinitesimalUnitsProjection_app (U : X.Opens)
    (a : Y.regularUnitSheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    -- Normalize the section types of the composed functors for simplification.
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj]
      ((infinitesimalUnitsProjection H).hom.app (op U)).hom
      (abelianSheafToGrpSheafObjEquiv Y.regularUnitSheaf
        (op (g ⁻¹ᵁ U)) (.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv X.additiveStructureSheaf (op U)
        (.ofAdd (((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U) a)) := by
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology Y
  let F := Opens.map g.base
  let φ := (dualNumberUnitsSheafIso H).hom ≫ prod.snd
  let E := (abelianSheafToGrpSheafPushforwardIso J K F).app Y.regularUnitSheaf
  let b := Multiplicative.ofAdd a
  let z := abelianSheafToGrpSheafObjEquiv ((F.sheafPushforwardContinuous _ J K).obj
    Y.regularUnitSheaf) (op U) b
  let m := ((abelianSheafToGrpSheaf J).map φ).hom.app (op U)
  let c := abelianSheafToGrpSheafObjEquiv Y.regularUnitSheaf (F.op.obj (op U)) b
  rw [infinitesimalUnitsProjection_def, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  calc
    (E.inv.hom.app (op U) ≫ m) c = m (E.inv.hom.app (op U) c) := GrpCat.comp_apply _ _ _
    _ = m z :=
      congrArg m (abelianSheafToGrpSheafPushforwardIso_inv_app_hom_app J K F _ _ _)
    _ = _ := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ (op U) b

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

/-- On sections, reduction of the unit sheaf is pullback by the zero section. -/
theorem dualNumberUnitsSheafReduction_app
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberUnitsSheafReduction H).hom.app (op U) v =
      Additive.ofMul (Units.map ((i.sectionRestriction hi).app (op U)).hom.toMonoidHom
        v.toMul) := by
  rw [dualNumberUnitsSheafReduction_def, dualNumberUnitsSheafIso_hom_fst_app,
    dualNumberSectionUnitsMulEquiv_fst_eq_sectionRestriction H U i hi hi']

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
