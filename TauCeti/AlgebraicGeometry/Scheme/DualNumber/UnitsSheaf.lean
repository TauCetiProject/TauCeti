/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.Sections
public import TauCeti.AlgebraicGeometry.Scheme.RegularUnits
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.CategoryTheory.Sites.TopologicalBasis

/-!
# Pushforward of units on a trivial first-order thickening

The pushforward of the unit sheaf splits into the original unit sheaf and the
additive structure sheaf. The affine-open splittings extend to the whole Zariski
site, and the kernel of reduction on the cohomology of the pushed-forward unit
sheaf is the cohomology of the additive structure sheaf.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TrivSqZeroExt DualNumber
  MonoidalCategory CartesianMonoidalCategory

universe u

attribute [local instance] AddCommGrpCat.cartesianMonoidalCategory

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

private abbrev affineOpen (X : Scheme.{u}) : X.affineOpens → X.Opens := Subtype.val

private theorem affineOpen_isBasis (X : Scheme.{u}) : Opens.IsBasis (Set.range (affineOpen X)) := by
  rw [Subtype.range_coe]
  exact X.isBasis_affineOpens

private abbrev thickeningUnits (g : Y ⟶ X) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
    ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)

private def affineUnitsPresheafIso :
    (inducedFunctor (affineOpen X)).op ⋙ (thickeningUnits g).obj ≅
      (inducedFunctor (affineOpen X)).op ⋙ X.unitsAndAdditiveStructurePresheaf :=
  NatIso.ofComponents (fun U ↦
    (dualNumberSectionUnitsAddEquiv H U.unop.val U.unop.property).toAddCommGrpIso)
    (fun {U V} i ↦ by
      ext v
      let j : V.unop.val ⟶ U.unop.val := (inducedFunctor (affineOpen X)).map i.unop
      have hU : IsAffineOpen U.unop.val := U.unop.property
      have hV : IsAffineOpen V.unop.val := V.unop.property
      let a : Additive (Γ(Y, g ⁻¹ᵁ U.unop.val))ˣ := v
      let r := Y.presheaf.map ((Opens.map g.base).map j).op
      let b : Additive (Γ(Y, g ⁻¹ᵁ V.unop.val))ˣ := CommRingCat.additiveUnits.map r a
      have hb : b.toMul = Units.map r.hom.toMonoidHom a.toMul :=
        CommRingCat.additiveUnits_map_apply r a
      let s : (X.unitsAndAdditiveStructurePresheaf).obj (op U.unop.val) :=
        dualNumberSectionUnitsAddEquiv H U.unop.val hU a
      -- Pushforward restricts along the preimage inclusion; the target tensor is pointwise.
      change dualNumberSectionUnitsAddEquiv H V.unop.val hV b =
        (X.unitsAndAdditiveStructurePresheaf).map j.op s
      rw [← X.unitsAndAdditiveStructurePresheafObjAddEquiv_apply _
        ((X.unitsAndAdditiveStructurePresheaf).map j.op s)]
      have hs : X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.unop.val) s =
          dualNumberSectionUnitsAddEquiv H U.unop.val hU a :=
        X.unitsAndAdditiveStructurePresheafObjAddEquiv_apply _ s
      rw [dualNumberSectionUnitsAddEquiv_apply H _ hV b,
        X.unitsAndAdditiveStructurePresheaf_map j.op s, hs,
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
def dualNumberUnitsPresheafIso :
    (TopCat.Presheaf.pushforward AddCommGrpCat g.base).obj
      (Y.presheaf ⋙ CommRingCat.additiveUnits) ≅ X.unitsAndAdditiveStructurePresheaf :=
  (sheafToPresheaf _ _).mapIso (dualNumberUnitsTensorSheafIso H)

private theorem dualNumberUnitsPresheafIso_hom_app_eq (U : X.affineOpens) :
    (dualNumberUnitsPresheafIso H).hom.app (op U.val) =
      (dualNumberSectionUnitsAddEquiv H U.val U.property).toAddCommGrpIso.hom := by
  let := TauCeti.TopologicalSpace.Opens.coverDense_inducedFunctor_subtypeVal X.isBasis_affineOpens
  rw [dualNumberUnitsPresheafIso, Functor.mapIso_hom]
  -- The restriction along the induced functor has the affine splitting component at `U`.
  exact congr_app (Functor.IsCoverDense.sheafHom_restrict_eq
    (ℱ' := X.regularUnitSheaf ⊗ X.additiveStructureSheaf)
    (affineUnitsPresheafIso H).hom) (op U)

/-- On an affine open the presheaf isomorphism is the sectionwise unit splitting. -/
theorem dualNumberUnitsPresheafIso_hom_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    X.unitsAndAdditiveStructurePresheafObjAddEquiv (op U.val)
        ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v) =
      (Additive.ofMul
        (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
          v.toMul).1,
        (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
          v.toMul).2.toAdd) := by
  rw [dualNumberUnitsPresheafIso_hom_app_eq]
  rw [X.unitsAndAdditiveStructurePresheafObjAddEquiv_apply]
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
theorem dualNumberUnitsSheafIso_hom_fst_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.fst).hom.app (op U.val) v =
      Additive.ofMul (dualNumberSectionUnitsMulEquiv H U.property.isCompact
        U.property.isQuasiSeparated v.toMul).1 := by
  rw [dualNumberUnitsSheafIso_hom_fst]
  -- The pointwise cartesian tensor projection is `Prod.fst` on the section pair.
  change ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v).1 = _
  rw [← X.unitsAndAdditiveStructurePresheafObjAddEquiv_apply (op U.val)
    ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v)]
  rw [dualNumberUnitsPresheafIso_hom_app]

/-- On an affine open the second sheaf projection is the additive coordinate of the unit
splitting. -/
theorem dualNumberUnitsSheafIso_hom_snd_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U.val) v =
      (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
        v.toMul).2.toAdd := by
  rw [dualNumberUnitsSheafIso_hom_snd]
  -- The pointwise cartesian tensor projection is `Prod.snd` on the section pair.
  change ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v).2 = _
  rw [← X.unitsAndAdditiveStructurePresheafObjAddEquiv_apply (op U.val)
    ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v)]
  rw [dualNumberUnitsPresheafIso_hom_app]

/-- Reduction of units of the thickening to the scalar units on the original scheme. -/
def dualNumberUnitsSheafReduction :
    (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf) ⟶
      X.regularUnitSheaf :=
  (dualNumberUnitsSheafIso H).hom ≫ prod.fst

/-- On sections, reduction of the unit sheaf is pullback by the zero section. -/
theorem dualNumberUnitsSheafReduction_app
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberUnitsSheafReduction H).hom.app (op U) v =
      Additive.ofMul (Units.map ((i.sectionRestriction hi).app (op U)).hom.toMonoidHom
        v.toMul) := by
  have hfst : (dualNumberUnitsSheafReduction H).hom =
      (dualNumberUnitsPresheafIso H).hom ≫
        fst (X.regularUnitSheaf).obj (X.additiveStructureSheaf).obj := by
    have h := congrArg (sheafToPresheaf _ _).map (dualNumberUnitsSheafIso_hom_fst H)
    rw [Functor.map_comp, Functor.map_comp] at h
    -- The cartesian tensor projections of sheaves have the underlying presheaf projections.
    exact h
  let ψ := Functor.whiskerRight (i.sectionRestriction hi) CommRingCat.additiveUnits
  have he : (dualNumberUnitsSheafReduction H).hom = ψ := by
    apply TopCat.Sheaf.hom_ext _ (X.regularUnitSheaf) (affineOpen_isBasis X)
    intro V
    rw [hfst, NatTrans.comp_app, dualNumberUnitsPresheafIso_hom_app_eq]
    ext a
    have hV : IsAffineOpen V.val := V.property
    let v' : Additive (Γ(Y, g ⁻¹ᵁ V.val))ˣ := a
    let r := (i.sectionRestriction hi).app (op V.val)
    -- Reduction is the unit coordinate of the affine splitting.
    change (dualNumberSectionUnitsAddEquiv H V.val hV v').1 = CommRingCat.additiveUnits.map r v'
    apply Additive.toMul.injective
    rw [dualNumberSectionUnitsAddEquiv_apply H _ hV v']
    exact (dualNumberSectionUnitsMulEquiv_fst_eq_sectionRestriction H hV.isCompact
      hV.isQuasiSeparated i hi hi' v'.toMul).trans (CommRingCat.additiveUnits_map_apply r v').symm
  rw [he, Functor.whiskerRight_app]
  apply Additive.toMul.injective
  exact CommRingCat.additiveUnits_map_apply _ _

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
  rw [dualNumberUnitsSheafReduction, dualNumberUnitsSheafIso_hom_fst]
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
def dualNumberUnitsCohomologyReductionKerToAdditive (n : ℕ) :
    (Sheaf.H.map (dualNumberUnitsSheafReduction H) n).ker ≃+
      (X.additiveStructureSheaf).H n :=
  (dualNumberUnitsCohomologyAddEquiv H n).kerFstEquivSnd
    (dualNumberUnitsCohomologyReduction_eq_fst H n)

/-- The kernel equivalence extracts the additive coordinate. -/
@[simp]
theorem dualNumberUnitsCohomologyReductionKerToAdditive_apply (n : ℕ)
    (x : (Sheaf.H.map (dualNumberUnitsSheafReduction H) n).ker) :
    dualNumberUnitsCohomologyReductionKerToAdditive H n x =
      (dualNumberUnitsCohomologyAddEquiv H n x).2 :=
  AddEquiv.kerFstEquivSnd_apply (dualNumberUnitsCohomologyAddEquiv H n)
    (dualNumberUnitsCohomologyReduction_eq_fst H n) x

/-- The inverse kernel equivalence inserts zero in the scalar coordinate. -/
@[simp]
theorem dualNumberUnitsCohomologyReductionKerToAdditive_symm_apply_coe (n : ℕ)
    (y : (X.additiveStructureSheaf).H n) :
    ((dualNumberUnitsCohomologyReductionKerToAdditive H n).symm y).val =
      (dualNumberUnitsCohomologyAddEquiv H n).symm (0, y) :=
  AddEquiv.coe_kerFstEquivSnd_symm_apply (dualNumberUnitsCohomologyAddEquiv H n)
    (dualNumberUnitsCohomologyReduction_eq_fst H n) y

end TauCeti.AlgebraicGeometry
