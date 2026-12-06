/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.Sections
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.CategoryTheory.Sites.Units
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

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

namespace TauCeti.AlgebraicGeometry

universe u

private abbrev ringToAddCommGrp : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- The sectionwise product of the presheaf of units and the additive structure presheaf. -/
@[expose]
def unitsAndAdditiveStructurePresheaf (X : Scheme.{u}) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive (Γ(X, U.unop))ˣ × Γ(X, U.unop))
  map i := AddCommGrpCat.ofHom
    ((Units.map (X.presheaf.map i).hom.toMonoidHom).toAdditive.prodMap
      (X.presheaf.map i).hom.toAddMonoidHom)
  map_id U := by
    rw [X.presheaf.map_id]
    -- An identity ring homomorphism induces the identity on both factors.
    rfl
  map_comp i j := by
    rw [X.presheaf.map_comp]
    -- Sectionwise restriction composes separately on units and on additive sections.
    rfl

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))

private def dualNumberSectionUnitsAddEquiv (U : X.Opens) (hU : IsAffineOpen U) :
    Additive (Γ(Y, g ⁻¹ᵁ U))ˣ ≃+ Additive (Γ(X, U))ˣ × Γ(X, U) :=
  let e := dualNumberSectionUnitsMulEquiv H hU.isCompact hU.isQuasiSeparated
  { toFun := fun v ↦ (Additive.ofMul (e v.toMul).1, (e v.toMul).2.toAdd)
    invFun := fun p ↦ Additive.ofMul (e.symm (p.1.toMul, Multiplicative.ofAdd p.2))
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply
    map_add' := e.map_mul }

@[simp]
private theorem dualNumberSectionUnitsAddEquiv_apply (U : X.Opens) (hU : IsAffineOpen U)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    dualNumberSectionUnitsAddEquiv H U hU v =
      let e := dualNumberSectionUnitsMulEquiv H hU.isCompact hU.isQuasiSeparated v.toMul
      (Additive.ofMul e.1, e.2.toAdd) :=
  rfl

private abbrev affineOpen (X : Scheme.{u}) : X.affineOpens → X.Opens := Subtype.val

private theorem affineOpen_isBasis (X : Scheme.{u}) : Opens.IsBasis (Set.range (affineOpen X)) := by
  rw [Subtype.range_coe]
  exact X.isBasis_affineOpens

private abbrev thickeningUnits (g : Y ⟶ X) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
    ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)

private def affineUnitsPresheafIso :
    (inducedFunctor (affineOpen X)).op ⋙ (thickeningUnits g).obj ≅
      (inducedFunctor (affineOpen X)).op ⋙ unitsAndAdditiveStructurePresheaf X :=
  NatIso.ofComponents (fun U ↦
    (dualNumberSectionUnitsAddEquiv H U.unop.val U.unop.property).toAddCommGrpIso)
    (fun {U V} i ↦ by
      ext v
      exact (dualNumberSectionUnitsMulEquiv_naturality H
        U.unop.property.isCompact U.unop.property.isQuasiSeparated
        ((inducedFunctor (affineOpen X)).map i.unop)
        V.unop.property.isCompact V.unop.property.isQuasiSeparated v.toMul))

variable (X) in
private abbrev unitsAndAdditiveStructureFan :
    BinaryFan (X.presheaf ⋙ CommRingCat.additiveUnits)
      (X.presheaf ⋙ ringToAddCommGrp) :=
  BinaryFan.mk
    (show unitsAndAdditiveStructurePresheaf X ⟶ X.presheaf ⋙ CommRingCat.additiveUnits from
      { app _ := AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
        naturality _ _ _ := rfl })
    (show unitsAndAdditiveStructurePresheaf X ⟶ X.presheaf ⋙ ringToAddCommGrp from
      { app _ := AddCommGrpCat.ofHom (AddMonoidHom.snd _ _)
        naturality _ _ _ := rfl })

variable (X) in
private def unitsAndAdditiveStructureFanIsLimit :
    IsLimit (unitsAndAdditiveStructureFan X) :=
  BinaryFan.IsLimit.mk _
    (fun l r ↦
      { app U := AddCommGrpCat.ofHom ((l.app U).hom.prod (r.app U).hom)
        naturality U V i := by
          ext v
          exact Prod.ext
            (ConcreteCategory.congr_hom (l.naturality i) v)
            (ConcreteCategory.congr_hom (r.naturality i) v) })
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun l r m hl hr ↦ by
      ext U v
      exact Prod.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app hl U) v)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hr U) v))

private abbrev unitsSheaf (X : Scheme.{u}) :=
  (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf

private abbrev additiveStructureSheaf (X : Scheme.{u}) :=
  (sheafCompose (Opens.grothendieckTopology X) ringToAddCommGrp).obj X.sheaf

private def unitsAndAdditiveStructureProductIso (X : Scheme.{u}) :
    unitsAndAdditiveStructurePresheaf X ≅ (unitsSheaf X ⨯ additiveStructureSheaf X).obj :=
  (unitsAndAdditiveStructureFanIsLimit X).conePointUniqueUpToIso (limit.isLimit _) ≪≫
    (PreservesLimitPair.iso (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat)
      (unitsSheaf X) (additiveStructureSheaf X)).symm

private def unitsAndAdditiveStructureSheaf (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨unitsAndAdditiveStructurePresheaf X,
    (Presheaf.isSheaf_of_iso_iff (unitsAndAdditiveStructureProductIso X)).2
      (unitsSheaf X ⨯ additiveStructureSheaf X).property⟩

private def dualNumberUnitsPresheafHom :
    (thickeningUnits g).obj ⟶ unitsAndAdditiveStructurePresheaf X :=
  TopCat.Sheaf.restrictHomEquivHom _ (unitsAndAdditiveStructureSheaf X)
    (affineOpen_isBasis X) (affineUnitsPresheafIso H).hom

private theorem dualNumberUnitsPresheafHom_app (U : X.affineOpens) :
    (dualNumberUnitsPresheafHom H).app (op U.val) =
      (dualNumberSectionUnitsAddEquiv H U.val U.property).toAddCommGrpIso.hom := by
  rw [dualNumberUnitsPresheafHom,
    TopCat.Sheaf.extend_hom_app (B := affineOpen X) (thickeningUnits g).obj
      (unitsAndAdditiveStructureSheaf X) (affineOpen_isBasis X) (affineUnitsPresheafIso H).hom U]
  -- The natural isomorphism was defined with these affine components.
  rfl

private def dualNumberUnitsBasisSheafHom : thickeningUnits g ⟶ unitsAndAdditiveStructureSheaf X :=
  ⟨dualNumberUnitsPresheafHom H⟩

private theorem isIso_dualNumberUnitsBasisSheafHom : IsIso (dualNumberUnitsBasisSheafHom H) :=
  TopCat.Sheaf.isIso_iff_isIso_basis (affineOpen_isBasis X) fun U ↦ by
    -- Underlying components of the extension are precisely the affine splittings.
    change IsIso ((dualNumberUnitsPresheafHom H).app (op U.val))
    rw [dualNumberUnitsPresheafHom_app]
    infer_instance

/-- The sectionwise unit splittings on affine opens extend to a presheaf
isomorphism on every open. -/
def dualNumberUnitsPresheafIso :
    (TopCat.Presheaf.pushforward AddCommGrpCat g.base).obj
      (Y.presheaf ⋙ CommRingCat.additiveUnits) ≅ unitsAndAdditiveStructurePresheaf X :=
  letI := isIso_dualNumberUnitsBasisSheafHom H
  (sheafToPresheaf _ _).mapIso (asIso (dualNumberUnitsBasisSheafHom H))

private theorem dualNumberUnitsPresheafIso_hom :
    (dualNumberUnitsPresheafIso H).hom = dualNumberUnitsPresheafHom H :=
  (rfl)

/-- On an affine open the presheaf isomorphism is the sectionwise unit splitting. -/
theorem dualNumberUnitsPresheafIso_hom_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    (dualNumberUnitsPresheafIso H).hom.app (op U.val) v =
      let e := dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
        v.toMul
      (Additive.ofMul e.1, e.2.toAdd) := by
  rw [dualNumberUnitsPresheafIso_hom, dualNumberUnitsPresheafHom_app]
  exact dualNumberSectionUnitsAddEquiv_apply H U.val U.property v

/-- The units on a trivial first-order thickening split as a product of sheaves on
the original scheme. The factors are regular units and the additive structure sheaf. -/
def dualNumberUnitsSheafIso :
    (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf) ≅
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf) ⨯
      ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj
        X.sheaf) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (dualNumberUnitsPresheafIso H ≪≫ unitsAndAdditiveStructureProductIso X)

private theorem dualNumberUnitsSheafIso_hom_hom :
    (dualNumberUnitsSheafIso H).hom.hom =
      (dualNumberUnitsPresheafIso H).hom ≫ (unitsAndAdditiveStructureProductIso X).hom :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat).map_preimage
    (X := thickeningUnits g) (Y := unitsSheaf X ⨯ additiveStructureSheaf X)
    (dualNumberUnitsPresheafIso H ≪≫ unitsAndAdditiveStructureProductIso X).hom

private theorem dualNumberUnitsSheafIso_hom_comp_projection
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {p : unitsSheaf X ⨯ additiveStructureSheaf X ⟶ F}
    {q : (unitsSheaf X).obj ⨯ (additiveStructureSheaf X).obj ⟶ F.obj}
    {r : unitsAndAdditiveStructurePresheaf X ⟶ F.obj}
    (hpres : (PreservesLimitPair.iso (sheafToPresheaf _ _) (unitsSheaf X)
      (additiveStructureSheaf X)).inv ≫ p.hom = q)
    (hproj : ((unitsAndAdditiveStructureFanIsLimit X).conePointUniqueUpToIso
      (limit.isLimit _)).hom ≫ q = r) :
    ((dualNumberUnitsSheafIso H).hom ≫ p).hom = (dualNumberUnitsPresheafIso H).hom ≫ r := by
  have hproduct : (unitsAndAdditiveStructureProductIso X).hom ≫ p.hom = r := by
    simp only [unitsAndAdditiveStructureProductIso, Iso.trans_hom, Category.assoc,
      Iso.symm_hom, hpres, hproj]
  have hcomp : ((dualNumberUnitsSheafIso H).hom ≫ p).hom =
      (dualNumberUnitsSheafIso H).hom.hom ≫ p.hom :=
    (sheafToPresheaf _ _).map_comp _ _
  refine hcomp.trans ?_
  rw [dualNumberUnitsSheafIso_hom_hom]
  -- Use the sectionwise description of the underlying pushed-forward presheaf.
  change ((dualNumberUnitsPresheafIso H).hom ≫ (unitsAndAdditiveStructureProductIso X).hom) ≫
      p.hom = (dualNumberUnitsPresheafIso H).hom ≫ r
  rw [Category.assoc, hproduct]

/-- On an affine open the second sheaf projection is the additive coordinate of the unit
splitting. -/
theorem dualNumberUnitsSheafIso_snd_app (U : X.affineOpens)
    (v : Additive (Γ(Y, g ⁻¹ᵁ U.val))ˣ) :
    ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U.val) v =
      (dualNumberSectionUnitsMulEquiv H U.property.isCompact U.property.isQuasiSeparated
        v.toMul).2.toAdd := by
  have hsnd : ((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom =
      (dualNumberUnitsPresheafIso H).hom ≫ (unitsAndAdditiveStructureFan X).snd :=
    dualNumberUnitsSheafIso_hom_comp_projection H
      (PreservesLimitPair.iso_inv_snd (sheafToPresheaf _ _) (unitsSheaf X)
        (additiveStructureSheaf X))
      (IsLimit.conePointUniqueUpToIso_hom_comp
        (unitsAndAdditiveStructureFanIsLimit X) (limit.isLimit _) ⟨WalkingPair.right⟩)
  rw [hsnd, NatTrans.comp_app]
  -- The pointwise fan uses the second projection of the product of additive groups.
  change ((dualNumberUnitsPresheafIso H).hom.app (op U.val) v).2 = _
  rw [dualNumberUnitsPresheafIso_hom_app]

/-- Reduction of units of the thickening to the scalar units on the original scheme. -/
def dualNumberUnitsSheafReduction :
    (TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf) ⟶
      (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf :=
  (dualNumberUnitsSheafIso H).hom ≫ prod.fst

/-- On sections, reduction of the unit sheaf is pullback by the zero section. -/
theorem dualNumberUnitsSheafReduction_app
    (i : X ⟶ Y) (hi : i ≫ g = 𝟙 X)
    (hi' : i ≫ Y ↘ Spec (.of R[ε]) = X ↘ Spec (.of R) ≫
      Spec.map (CommRingCat.ofHom (fstHom R R R : R[ε] →+* R)))
    (U : X.Opens) (v : Additive (Γ(Y, g ⁻¹ᵁ U))ˣ) :
    (dualNumberUnitsSheafReduction H).hom.app (op U) v =
      Additive.ofMul (Units.map ((sectionRestriction i hi).app (op U)).hom.toMonoidHom
        v.toMul) := by
  have hfst : (dualNumberUnitsSheafReduction H).hom =
      (dualNumberUnitsPresheafIso H).hom ≫ (unitsAndAdditiveStructureFan X).fst :=
    dualNumberUnitsSheafIso_hom_comp_projection H
      (PreservesLimitPair.iso_inv_fst (sheafToPresheaf _ _) (unitsSheaf X)
        (additiveStructureSheaf X))
      (IsLimit.conePointUniqueUpToIso_hom_comp
        (unitsAndAdditiveStructureFanIsLimit X) (limit.isLimit _) ⟨WalkingPair.left⟩)
  let ψ := Functor.whiskerRight (sectionRestriction i hi) CommRingCat.additiveUnits
  have he : (dualNumberUnitsSheafReduction H).hom = ψ := by
    apply TopCat.Sheaf.hom_ext _ (unitsSheaf X) (affineOpen_isBasis X)
    intro V
    rw [hfst, NatTrans.comp_app, dualNumberUnitsPresheafIso_hom]
    -- The basis inclusion sends an affine open to its underlying open.
    change (dualNumberUnitsPresheafHom H).app (op V.val) ≫ _ = _
    rw [dualNumberUnitsPresheafHom_app]
    ext a
    exact congrArg Additive.ofMul
      (dualNumberSectionUnitsMulEquiv_fst H V.property.isCompact V.property.isQuasiSeparated
        i hi hi' a.toMul)
  rw [he]
  -- Whiskering by additiveUnits applies Units.map to each ring homomorphism.
  rfl

/-- The cohomology of the units of the thickening, pushed to the original space,
splits into the cohomology of the original units and of the additive structure sheaf. -/
def dualNumberUnitsCohomologyAddEquiv (n : ℕ) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)).H n ≃+
      (((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf).H n) ×
      (((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj X.sheaf).H n) :=
  let C := Sheaf.functorH (Opens.grothendieckTopology X) n
  (C.mapIso (dualNumberUnitsSheafIso H) ≪≫
    PreservesLimitPair.iso C _ _ ≪≫
    (limit.isLimit _).conePointUniqueUpToIso (AddCommGrpCat.binaryProductLimitCone _ _).isLimit
    ).addCommGroupIsoToAddEquiv

private theorem mapProductIso_hom_comp_projection {D : Type*} [Category* D]
    {A B F G : D} [HasBinaryProduct F G] (C : D ⥤ AddCommGrpCat.{u})
    [PreservesLimit (pair F G) C] (e : A ≅ F ⨯ G) {W : AddCommGrpCat.{u}}
    (comparison : C.obj F ⨯ C.obj G ≅ W)
    {p : F ⨯ G ⟶ B} {q : C.obj F ⨯ C.obj G ⟶ C.obj B} {r : W ⟶ C.obj B}
    (hproj : comparison.hom ≫ r = q)
    (hpres : (PreservesLimitPair.iso C F G).hom ≫ q = C.map p) :
    (C.mapIso e ≪≫ PreservesLimitPair.iso C F G ≪≫ comparison).hom ≫ r =
      C.map (e.hom ≫ p) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, hproj, hpres, Functor.map_comp]

private theorem dualNumberUnitsCohomologyAddEquiv_projection (n : ℕ) (side : WalkingPair)
    (v : (thickeningUnits g).H n) :
    match side with
    | .left => (dualNumberUnitsCohomologyAddEquiv H n v).1 =
        Sheaf.H.map (dualNumberUnitsSheafReduction H) n v
    | .right => (dualNumberUnitsCohomologyAddEquiv H n v).2 =
        Sheaf.H.map ((dualNumberUnitsSheafIso H).hom ≫ prod.snd) n v := by
  let C := Sheaf.functorH (Opens.grothendieckTopology X) n
  let P := AddCommGrpCat.binaryProductLimitCone
    (C.obj (unitsSheaf X)) (C.obj (additiveStructureSheaf X))
  let comparison := (limit.isLimit _).conePointUniqueUpToIso P.isLimit
  have hproj (j : Discrete WalkingPair) :
      comparison.hom ≫ P.cone.π.app j = (limit.cone _).π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) P.isLimit j
  cases side
  · exact congrArg (fun q ↦ q.hom v)
      (mapProductIso_hom_comp_projection C (dualNumberUnitsSheafIso H) comparison
        (p := prod.fst) (hproj ⟨.left⟩) (by simp))
  · exact congrArg (fun q ↦ q.hom v)
      (mapProductIso_hom_comp_projection C (dualNumberUnitsSheafIso H) comparison
        (p := prod.snd) (hproj ⟨.right⟩) (by simp))

/-- The scalar component on cohomology is induced by the reduction morphism of the unit sheaf. -/
@[simp]
theorem dualNumberUnitsCohomologyAddEquiv_fst (n : ℕ)
    (v : ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)).H n) :
    (dualNumberUnitsCohomologyAddEquiv H n v).1 =
      Sheaf.H.map (dualNumberUnitsSheafReduction H) n v :=
  dualNumberUnitsCohomologyAddEquiv_projection H n .left v

/-- The additive component on cohomology is induced by the second projection of the
unit-sheaf splitting. -/
@[simp]
theorem dualNumberUnitsCohomologyAddEquiv_snd (n : ℕ)
    (v : ((TopCat.Sheaf.pushforward AddCommGrpCat g.base).obj
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology Y)).obj Y.sheaf)).H n) :
    (dualNumberUnitsCohomologyAddEquiv H n v).2 =
      Sheaf.H.map ((dualNumberUnitsSheafIso H).hom ≫ prod.snd) n v :=
  dualNumberUnitsCohomologyAddEquiv_projection H n .right v

/-- The cohomology of the additive structure sheaf is the kernel of reduction on the
cohomology of the pushed-forward unit sheaf of the thickening. -/
def dualNumberUnitsCohomologyReductionKerAddEquiv (n : ℕ) :
    (Sheaf.H.map (dualNumberUnitsSheafReduction H) n).ker ≃+
      Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  let e := dualNumberUnitsCohomologyAddEquiv H n
  { toFun := fun x ↦ (e x).2
    invFun := fun y ↦ ⟨e.symm (0, y), by
      rw [AddMonoidHom.mem_ker, ← dualNumberUnitsCohomologyAddEquiv_fst]
      exact congrArg Prod.fst (e.apply_symm_apply (0, y))⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      apply e.injective
      refine (e.apply_symm_apply _).trans (Prod.ext ?_ rfl)
      rw [dualNumberUnitsCohomologyAddEquiv_fst]
      exact (AddMonoidHom.mem_ker.mp x.property).symm
    right_inv := fun y ↦ congrArg Prod.snd (e.apply_symm_apply (0, y))
    map_add' := fun x y ↦ congrArg Prod.snd (e.map_add x y) }

/-- The kernel equivalence takes the additive coordinate of the cohomology splitting. -/
@[simp]
theorem dualNumberUnitsCohomologyReductionKerAddEquiv_apply (n : ℕ)
    (x : (Sheaf.H.map (dualNumberUnitsSheafReduction H) n).ker) :
    dualNumberUnitsCohomologyReductionKerAddEquiv H n x =
      (dualNumberUnitsCohomologyAddEquiv H n x).2 :=
  (rfl)

/-- The inverse kernel equivalence inserts zero in the scalar coordinate. -/
@[simp]
theorem dualNumberUnitsCohomologyReductionKerAddEquiv_symm_apply_coe (n : ℕ)
    (y : Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :
    ((dualNumberUnitsCohomologyReductionKerAddEquiv H n).symm y).val =
      (dualNumberUnitsCohomologyAddEquiv H n).symm (0, y) :=
  (rfl)

end TauCeti.AlgebraicGeometry
