/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.LinearTensor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic
-- Compute the restriction comparisons and pure action data in the coherence proofs.
import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Basic
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Coherence
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.LinearTensor

/-!
# Tensor comparison for arbitrary Deligne-product objects

Extend the two-sided tensor comparison to finite matrix families, naturally in
both matrix families and the acted-on object. The finite-family endofunctor is
the biproduct of its pure summands. The comparison satisfies both unit identities.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 2.1.5, Example 7.4.2, and Example 7.9.14.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace TauCeti.DeligneProduct

universe w u

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

local instance : HasFiniteBiproducts (C ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Every finite-family two-sided endofunctor is additive in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Additive :=
  inferInstanceAs (⨁ fun i ↦ tensorRight (unmop (M.X i).snd) ⋙ tensorLeft (M.X i).fst).Additive

/-- The Deligne extension has the carrier of the biproduct of its linear tensor summands. -/
theorem twoSidedTensorSummands_obj (M : DeligneProduct k C Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj M =
      ⨁ fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i) := by
  rw [twoSidedTensorFunctor_obj]
  congr 1

/-- The Deligne extension is the biproduct of its linear tensor summand functors. -/
noncomputable def twoSidedTensorSummandsIso (M : DeligneProduct k C Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj M ≅
      ⨁ fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i) :=
  eqToIso (twoSidedTensorSummands_obj k C M)

/-- The summand comparison is transport along the defining object comparison. -/
@[simp]
theorem twoSidedTensorSummandsIso_hom_app (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    (twoSidedTensorSummandsIso k C M).hom.app Z =
      eqToHom (congrArg (fun H : C ⥤ C ↦ H.obj Z) (twoSidedTensorSummands_obj k C M)) := by
  simp only [twoSidedTensorSummandsIso, eqToIso.hom, eqToHom_app]

/-- The inverse summand comparison reverses the defining object comparison. -/
@[simp]
theorem twoSidedTensorSummandsIso_inv_app (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    (twoSidedTensorSummandsIso k C M).inv.app Z =
      eqToHom (congrArg (fun H : C ⥤ C ↦ H.obj Z) (twoSidedTensorSummands_obj k C M).symm) := by
  simp only [twoSidedTensorSummandsIso, eqToIso.inv, eqToHom_app]

/-- Every finite-family two-sided endofunctor is scalar-linear in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Linear k := by
  have : (⨁ fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i)).Linear k :=
    { map_smul := by
        intro Z Z' f a
        simp only [biproduct_functor_map_eq_sum, Functor.map_smul, Linear.comp_smul,
          Linear.smul_comp, Finset.smul_sum] }
  exact Functor.linear_of_iso k (twoSidedTensorSummandsIso k C M).symm

/-- Source bifunctor of the Deligne tensor comparison. -/
private noncomputable def tensorComparisonSource :
    DeligneProduct k C Cᴹᵒᵖ ⥤ DeligneProduct k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
    (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C)
/-- Composition bifunctor in the left-action order. -/
private noncomputable def tensorComparisonTarget :
    DeligneProduct k C Cᴹᵒᵖ ⥤ DeligneProduct k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  twoSidedTensorFunctor k C ⋙ Functor.whiskeringRight C C C ⋙
    (Functor.whiskeringLeft _ _ _).obj (twoSidedTensorFunctor k C)
private instance : (tensorComparisonSource k C).Additive := by
  dsimp only [tensorComparisonSource]
  infer_instance
private instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((tensorComparisonSource k C).obj M).Additive := by
  -- Evaluation of the curried tensor source is tensoring by M followed by F.
  change (tensorLeft M ⋙ twoSidedTensorFunctor k C).Additive
  infer_instance
private instance : (tensorComparisonTarget k C).Additive := by
  dsimp only [tensorComparisonTarget]
  infer_instance
private instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((tensorComparisonTarget k C).obj M).Additive := by
  -- Evaluation of the target is composition with the endofunctor F(M).
  change (twoSidedTensorFunctor k C ⋙
    (Functor.whiskeringRight C C C).obj ((twoSidedTensorFunctor k C).obj M)).Additive
  infer_instance
/-- Restrict the Deligne extension to one-term linear tensor families. -/
noncomputable def tensorEmbeddingIso :
    Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedLinearTensorFunctor k C := by
  -- The Deligne functor is the matrix lift of the linear tensor lift.
  change Mat_.embedding _ ⋙ Mat_.lift (LinearTensor.lift k (twoSidedTensorBifunctor C)) ≅ _
  refine Mat_.embeddingLiftIso _ ≪≫ NatIso.ofComponents (fun P ↦ ?_) ?_
  · exact eqToIso (twoSidedTensorBifunctor_obj_obj C P.fst P.snd)
  · intro P Q f
    ext Z
    dsimp only [eqToIso.hom, twoSidedLinearTensorFunctor]
    -- Evaluate the naturality equation through the semireducible endofunctor carriers.
    repeat' first | erw [NatTrans.comp_app] | erw [eqToHom_app]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    repeat' erw [Category.comp_id]

/-- The restriction comparison projects the one-term biproduct with its object transport. -/
@[simp]
theorem tensorEmbeddingIso_hom_app (P : LinearTensor k C Cᴹᵒᵖ) :
    (tensorEmbeddingIso k C).hom.app P =
      eqToHom (twoSidedTensorFunctor_obj k C ((Mat_.embedding _).obj P)) ≫
        biproduct.desc (fun _ : PUnit ↦
          eqToHom (twoSidedTensorBifunctor_obj_obj C P.fst P.snd)) := by
  -- The defining object comparison is identity at the lifted biproduct carrier.
  change (Mat_.embeddingLiftIso (LinearTensor.lift k (twoSidedTensorBifunctor C))).hom.app P ≫
    eqToHom (twoSidedTensorBifunctor_obj_obj C P.fst P.snd) = 𝟙 _ ≫ biproduct.desc _
  erw [Mat_.embeddingLiftIso_hom_app, Category.id_comp]
  apply biproduct.hom_ext'
  intro i
  -- Check the projection formula after precomposing with each summand inclusion.
  erw [biproduct.ι_desc_assoc, biproduct.ι_desc, Category.id_comp]
  exact (Eq.refl _).symm

/-- The inverse restriction comparison includes the summand with its inverse object transport. -/
@[simp]
theorem tensorEmbeddingIso_inv_app (P : LinearTensor k C Cᴹᵒᵖ) :
    (tensorEmbeddingIso k C).inv.app P =
      biproduct.lift (fun _ : PUnit ↦
        eqToHom (twoSidedTensorBifunctor_obj_obj C P.fst P.snd).symm) ≫
          eqToHom (twoSidedTensorFunctor_obj k C ((Mat_.embedding _).obj P)).symm := by
  -- The defining object comparison is identity at the lifted biproduct carrier.
  change eqToHom (twoSidedTensorBifunctor_obj_obj C P.fst P.snd).symm ≫
    (Mat_.embeddingLiftIso (LinearTensor.lift k (twoSidedTensorBifunctor C))).inv.app P =
      biproduct.lift _ ≫ 𝟙 _
  erw [Mat_.embeddingLiftIso_inv_app, Category.comp_id]
  apply biproduct.hom_ext
  intro i
  -- Check the inverse formula after postcomposing with each summand projection.
  erw [Category.assoc, biproduct.lift_π, Category.comp_id]
  repeat' erw [eqToHom_refl]
  exact (Eq.refl _).symm

/-- Naturality of the restriction comparison, evaluated on an acted-on object. -/
theorem tensorEmbeddingIso_hom_naturality_app {P Q : LinearTensor k C Cᴹᵒᵖ}
    (f : P ⟶ Q) (Z : C) :
    ((twoSidedTensorFunctor k C).map ((Mat_.embedding _).map f)).app Z ≫
        ((tensorEmbeddingIso k C).app Q).hom.app Z =
      ((tensorEmbeddingIso k C).app P).hom.app Z ≫
        ((twoSidedLinearTensorFunctor k C).map f).app Z := by
  exact congrArg (fun h ↦ h.app Z) ((tensorEmbeddingIso k C).hom.naturality f)

/-- Naturality in the acted-on object of the forward restriction comparison. -/
theorem tensorEmbeddingIso_hom_app_naturality (P : LinearTensor k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map h ≫
        ((tensorEmbeddingIso k C).app P).hom.app Z' =
      ((tensorEmbeddingIso k C).app P).hom.app Z ≫
        ((twoSidedLinearTensorFunctor k C).obj P).map h :=
  ((tensorEmbeddingIso k C).hom.app P).naturality h

/-- Naturality in the acted-on object of the inverse restriction comparison. -/
theorem tensorEmbeddingIso_inv_app_naturality (P : LinearTensor k C Cᴹᵒᵖ)
    {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedLinearTensorFunctor k C).obj P).map h ≫
        ((tensorEmbeddingIso k C).app P).inv.app Z' =
      ((tensorEmbeddingIso k C).app P).inv.app Z ≫
        ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map h :=
  ((tensorEmbeddingIso k C).inv.app P).naturality h

open scoped MonoidalLeftAction
/-- Use the complete pure action while transporting its associativity comparison. -/
noncomputable local instance : MonoidalLeftAction (LinearTensor k C Cᴹᵒᵖ) C :=
  twoSidedLinearTensorAction k C


/-- Transport the pure comparison along the monoidal embedding and its restriction. -/
private noncomputable def tensorComparisonPureNatIso :
    (Mat_.embedding _ ⋙ curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ))) ⋙
        (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C) ≅
      (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C) ⋙
        Functor.whiskeringRight C C C ⋙
          (Functor.whiskeringLeft _ _ _).obj
            (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C) :=
  Functor.isoWhiskerRight (Mat_.embeddingTensorNatIso (C := LinearTensor k C Cᴹᵒᵖ))
    ((Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C)) ≪≫
    Functor.associator (curriedTensor (LinearTensor k C Cᴹᵒᵖ))
      ((Functor.whiskeringRight _ _ _).obj (Mat_.embedding _))
      ((Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C)) ≪≫
    Functor.isoWhiskerLeft (curriedTensor (LinearTensor k C Cᴹᵒᵖ))
      (Functor.whiskeringRightObjCompIso (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ))
        (twoSidedTensorFunctor k C)) ≪≫
    Functor.isoWhiskerLeft (curriedTensor (LinearTensor k C Cᴹᵒᵖ))
      ((Functor.whiskeringRight _ _ _).mapIso (tensorEmbeddingIso k C)) ≪≫
    MonoidalLeftAction.actionAssocNatIso (LinearTensor k C Cᴹᵒᵖ) C ≪≫
    ((bifunctorComp₂₃Functor.mapIso (tensorEmbeddingIso k C).symm).app
      (twoSidedLinearTensorFunctor k C)) ≪≫
    ((bifunctorComp₂₃Functor.obj (Mat_.embedding _ ⋙ twoSidedTensorFunctor k C)).mapIso
      (tensorEmbeddingIso k C).symm)


/-- Components of the transported pure comparison. -/
private theorem tensorComparisonPureNatIso_hom_app_app (P Q : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (((tensorComparisonPureNatIso k C).hom.app P).app Q).app Z =
      ((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _) P Q)).app Z ≫
        ((tensorEmbeddingIso k C).app (P ⊗ Q)).hom.app Z ≫ (αₗ P Q Z).hom ≫
          ((tensorEmbeddingIso k C).app P).inv.app (Q ⊙ₗ Z : C) ≫
            ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
              (((tensorEmbeddingIso k C).app Q).inv.app Z) := by
  -- Keep restriction comparisons intact while expanding the transported comparison.
  simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.whiskeringRight_obj_obj,
    curriedTensor_obj_obj, tensorComparisonPureNatIso, bifunctorComp₂₃Functor_obj,
    bifunctorComp₂₃FunctorObj_obj,
    Functor.mapIso_symm, Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.mapIso_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskeringRight_obj_map,
    Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, Mat_.embeddingTensorNatIso_hom_app_app,
    Mat_.embedding_μ,
    twoSidedTensorFunctor_map, Mat_.tensorObj_ι, Mat_.tensorObj_X, LinearTensor.lift_obj,
    Mat_.embeddingTensorIso_hom_apply, Functor.whiskeringRightObjCompIso_hom_app_app,
    Functor.whiskeringRight_map_app_app, Category.assoc, eqToHom_app, Iso.app_hom,
    twoSidedLinearTensorAction_actionAssocIso_hom, twoSidedTensorPairAssocIso_hom_app,
    whiskerLeft_comp, Iso.app_inv]
  -- Evaluate the remaining composition-bifunctor comparisons through their curried carriers.
  repeat' first | erw [Iso.trans_hom] | erw [NatTrans.comp_app]
  simp only [LinearTensor.lift_obj, Mat_.embeddingLiftIso_hom_app, bifunctorComp₂₃_obj,
    bifunctorComp₂₃Obj_obj_obj, Functor.comp_obj, Functor.whiskeringRight_obj_obj,
    MonoidalLeftAction.actionAssocNatIso_hom_app_app_app,
    twoSidedLinearTensorAction_actionAssocIso_hom,
    twoSidedTensorPairAssocIso_hom_app, whiskerLeft_comp, Mat_.embeddingLiftIso_inv_app,
    Functor.whiskeringLeft_obj_obj,
    bifunctorComp₂₃FunctorObj, Iso.symm_hom, Functor.mapIso_inv, Category.assoc, Functor.map_comp]
  -- Normalize the remaining restriction map under F and reassociate its components.
  erw [tensorEmbeddingIso]
  repeat' first | erw [Iso.trans_inv] | erw [NatTrans.comp_app] |
    erw [Functor.map_comp] | erw [Category.assoc]
  simp only [NatIso.ofComponents_inv_app]
  exact (Eq.refl _).symm

/-- The Deligne two-sided tensor comparison, natural in both matrix families and the
acted-on object. See `twoSidedTensorFunctor_map_leftUnitor` and
`twoSidedTensorFunctor_map_rightUnitor` for its unit compatibilities. -/
noncomputable def twoSidedTensorAssocNatIso :
    curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C) ≅
        twoSidedTensorFunctor k C ⋙ Functor.whiskeringRight C C C ⋙
          (Functor.whiskeringLeft _ _ _).obj (twoSidedTensorFunctor k C) := by
  -- The source and target aliases are the two additive curried comparison functors.
  change tensorComparisonSource k C ≅ tensorComparisonTarget k C
  apply Mat_.natIsoOfEmbeddingBifunctor
  exact tensorComparisonPureNatIso k C

/-- The Deligne unit comparison is the restricted pure action unit comparison. -/
theorem tensorEmbeddingIso_unit :
    twoSidedTensorUnitIso k C =
      (tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ≪≫
        MonoidalLeftAction.actionUnitNatIso (LinearTensor k C Cᴹᵒᵖ) C := by
  apply Iso.ext
  apply NatTrans.ext
  funext Z
  rfl


/-- On one-term families, the comparison is the transported pure comparison. -/
@[simp]
theorem twoSidedTensorAssocNatIso_hom_app_embedding (P Q : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (((twoSidedTensorAssocNatIso k C).hom.app ((Mat_.embedding _).obj P)).app
      ((Mat_.embedding _).obj Q)).app Z =
      ((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _) P Q)).app Z ≫
        ((tensorEmbeddingIso k C).app (P ⊗ Q)).hom.app Z ≫ (αₗ P Q Z).hom ≫
          ((tensorEmbeddingIso k C).app P).inv.app (Q ⊙ₗ Z : C) ≫
            ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
              (((tensorEmbeddingIso k C).app Q).inv.app Z) := by
  change (((Mat_.natIsoOfEmbeddingBifunctor (F := tensorComparisonSource k C)
    (G := tensorComparisonTarget k C) (tensorComparisonPureNatIso k C)).hom.app
    ((Mat_.embedding _).obj P)).app ((Mat_.embedding _).obj Q)).app Z = _
  -- The curried restriction endpoints are semireducible functor aliases.
  erw [Mat_.natIsoOfEmbeddingBifunctor_hom_app_embedding_embedding]
  exact tensorComparisonPureNatIso_hom_app_app k C P Q Z

omit [HasFiniteBiproducts C] in
/-- Naturality of the pure action unit in the linear tensor functor form. -/
private theorem tensorPureUnit_hom_naturality {Z Z' : C} (h : Z ⟶ Z') :
    ((twoSidedLinearTensorFunctor k C).obj (𝟙_ (LinearTensor k C Cᴹᵒᵖ))).map h ≫
        (λₗ[LinearTensor k C Cᴹᵒᵖ] Z').hom =
      (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom ≫ h :=
  (MonoidalLeftAction.actionUnitNatIso (LinearTensor k C Cᴹᵒᵖ) C).hom.naturality h

/-- The Deligne unit is the restriction unit followed by the pure action unit. -/
private theorem tensorUnitIso_hom_app_via_embedding (Z : C) :
    (twoSidedTensorUnitIso k C).hom.app Z =
      ((tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ))).hom.app Z ≫
        (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom := by
  rw [tensorEmbeddingIso_unit]
  rfl

/-- The unit component of the transported tensor comparison simplifies by restriction naturality. -/
private theorem tensorComparisonLeftUnit_embedding (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app
        ((Mat_.embedding _).obj P)).app Z ≫
          (twoSidedTensorUnitIso k C).hom.app
            (((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).obj Z) =
      ((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _)
          (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P)).app Z ≫
        ((tensorEmbeddingIso k C).app ((𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ⊗ P)).hom.app Z ≫
          (αₗ (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P Z).hom ≫
            (λₗ[LinearTensor k C Cᴹᵒᵖ] (P ⊙ₗ Z : C)).hom ≫
              ((tensorEmbeddingIso k C).app P).inv.app Z := by
  have hn := tensorEmbeddingIso_hom_app_naturality k C
    (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) (((tensorEmbeddingIso k C).app P).inv.app Z)
  have hu := tensorPureUnit_hom_naturality k C (((tensorEmbeddingIso k C).app P).inv.app Z)
  -- The Deligne tensor unit is the embedded pure tensor unit.
  erw [twoSidedTensorAssocNatIso_hom_app_embedding k C (𝟙_ _) P Z,
    tensorUnitIso_hom_app_via_embedding]
  -- Pin the C-valued carriers of the curried comparison before normalizing composition.
  change (((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _)
    (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P)).app Z ≫
    ((tensorEmbeddingIso k C).app ((𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ⊗ P)).hom.app Z ≫
    (αₗ (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P Z).hom ≫
    ((tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ))).inv.app (P ⊙ₗ Z : C) ≫
    ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj
      (𝟙_ (LinearTensor k C Cᴹᵒᵖ)))).map (((tensorEmbeddingIso k C).app P).inv.app Z)) ≫
    (((tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ))).hom.app
      (((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).obj Z) ≫
      (λₗ[LinearTensor k C Cᴹᵒᵖ]
        (((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).obj Z)).hom) = _
  simp only [Category.assoc]
  rw [reassoc_of% hn]
  -- Cancel the inverse restriction through the pure action object alias.
  erw [Iso.inv_hom_id_app_assoc]
  -- Unit naturality uses the same semireducible F-object carrier.
  erw [hu]
  exact (Eq.refl _).symm

/-- The other unit component simplifies by inverse restriction naturality. -/
private theorem tensorComparisonRightUnit_embedding (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    (((twoSidedTensorAssocNatIso k C).hom.app ((Mat_.embedding _).obj P)).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
          ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
            ((twoSidedTensorUnitIso k C).hom.app Z) =
      ((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _) P
          (𝟙_ (LinearTensor k C Cᴹᵒᵖ)))).app Z ≫
        ((tensorEmbeddingIso k C).app (P ⊗ 𝟙_ (LinearTensor k C Cᴹᵒᵖ))).hom.app Z ≫
          (αₗ P (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) Z).hom ≫
            ((twoSidedLinearTensorFunctor k C).obj P).map
              (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom ≫ ((tensorEmbeddingIso k C).app P).inv.app Z := by
  have hn := tensorEmbeddingIso_inv_app_naturality k C P
    (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom
  -- The Deligne tensor unit is the embedded pure tensor unit.
  erw [twoSidedTensorAssocNatIso_hom_app_embedding k C P (𝟙_ _) Z,
    tensorUnitIso_hom_app_via_embedding]
  -- Pin the C-valued carriers before evaluating the mapped unit comparison.
  change (((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _) P
    (𝟙_ (LinearTensor k C Cᴹᵒᵖ)))).app Z ≫
    ((tensorEmbeddingIso k C).app (P ⊗ 𝟙_ (LinearTensor k C Cᴹᵒᵖ))).hom.app Z ≫
    (αₗ P (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) Z).hom ≫
    ((tensorEmbeddingIso k C).app P).inv.app
      ((𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ⊙ₗ Z : C) ≫
    ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
      (((tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ))).inv.app Z)) ≫
    ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
      (((tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ))).hom.app Z ≫
        (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom) = _
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  -- The remaining identity map has a semireducible endofunctor carrier.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← hn]

/-- Left unit compatibility on one-term families. -/
private theorem tensorLeftUnit_embedding (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (λ_ ((Mat_.embedding _).obj P)).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app
        ((Mat_.embedding _).obj P)).app Z ≫
          (twoSidedTensorUnitIso k C).hom.app
            (((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).obj Z) := by
  have he := tensorEmbeddingIso_hom_naturality_app k C (λ_ P).hom Z
  have hp : ((twoSidedLinearTensorFunctor k C).map (λ_ P).hom).app Z =
      (αₗ (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P Z).hom ≫
        (λₗ[LinearTensor k C Cᴹᵒᵖ] (P ⊙ₗ Z : C)).hom :=
    MonoidalLeftAction.leftUnitor_actionHom P Z
  -- Evaluate the monoidal embedding's unit law before applying the component API.
  erw [Mat_.embedding_leftUnitality P, Functor.map_comp, NatTrans.comp_app,
    tensorComparisonLeftUnit_embedding]
  rw [← reassoc_of% hp, ← reassoc_of% he]
  erw [Iso.hom_inv_id_app, Category.comp_id]
  exact (Eq.refl _).symm

/-- Left unit comparison obtained from the tensor and action-unit comparisons. -/
private noncomputable def tensorLeftUnitNatIso :
    tensorLeft (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedTensorFunctor k C :=
  (twoSidedTensorAssocNatIso k C).app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      ((Functor.whiskeringRight C C C).mapIso (twoSidedTensorUnitIso k C)) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      Functor.whiskeringRightObjIdIso ≪≫
    Functor.rightUnitor (twoSidedTensorFunctor k C)

/-- Components of the bundled left unit comparison. -/
private theorem tensorLeftUnitNatIso_hom_app (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((tensorLeftUnitNatIso k C).hom.app M).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app M).app Z ≫
        (twoSidedTensorUnitIso k C).hom.app (((twoSidedTensorFunctor k C).obj M).obj Z) := by
  -- Whiskering by the identity functor and the functor unitor have identity components.
  change (((twoSidedTensorAssocNatIso k C).hom.app
    (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app M).app Z ≫
      ((twoSidedTensorUnitIso k C).hom.app (((twoSidedTensorFunctor k C).obj M).obj Z) ≫
        𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.comp_id]

/-- The left unit identity extends from one-term families to arbitrary matrix families. -/
private theorem tensorLeftUnitNatIso_eq :
    tensorLeftUnitNatIso k C =
      Functor.isoWhiskerRight (leftUnitorNatIso (DeligneProduct k C Cᴹᵒᵖ))
        (twoSidedTensorFunctor k C) ≪≫ Functor.leftUnitor (twoSidedTensorFunctor k C) := by
  apply Iso.ext
  apply Mat_.natTrans_ext_on_embedding
  intro P
  apply NatTrans.ext
  funext Z
  rw [tensorLeftUnitNatIso_hom_app]
  -- The whiskered unitor and functor unitor evaluate to the mapped unitor and identity.
  change _ = ((twoSidedTensorFunctor k C).map (λ_ ((Mat_.embedding _).obj P)).hom).app Z ≫ 𝟙 _
  rw [Category.comp_id]
  exact (tensorLeftUnit_embedding k C P Z).symm

/-- The Deligne action tensor and unit comparisons satisfy left unit compatibility. -/
theorem twoSidedTensorFunctor_map_leftUnitor (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (λ_ M).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app M).app Z ≫
        (twoSidedTensorUnitIso k C).hom.app (((twoSidedTensorFunctor k C).obj M).obj Z) := by
  have h := congrArg (fun a ↦ (a.hom.app M).app Z) (tensorLeftUnitNatIso_eq k C)
  rw [tensorLeftUnitNatIso_hom_app] at h
  -- The whiskered unitor and functor unitor evaluate to the mapped unitor and identity.
  change _ = ((twoSidedTensorFunctor k C).map (λ_ M).hom).app Z ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  exact h.symm

/-- Right unit compatibility on one-term families. -/
private theorem tensorRightUnit_embedding (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (ρ_ ((Mat_.embedding _).obj P)).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app ((Mat_.embedding _).obj P)).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
          ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
            ((twoSidedTensorUnitIso k C).hom.app Z) := by
  have he := tensorEmbeddingIso_hom_naturality_app k C (ρ_ P).hom Z
  have hp : ((twoSidedLinearTensorFunctor k C).map (ρ_ P).hom).app Z =
      (αₗ P (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) Z).hom ≫
        ((twoSidedLinearTensorFunctor k C).obj P).map
          (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom :=
    MonoidalLeftAction.rightUnitor_actionHom P Z
  -- Evaluate the monoidal embedding's unit law before applying the component API.
  erw [Mat_.embedding_rightUnitality P, Functor.map_comp, NatTrans.comp_app,
    tensorComparisonRightUnit_embedding]
  rw [← reassoc_of% hp, ← reassoc_of% he]
  erw [Iso.hom_inv_id_app, Category.comp_id]
  exact (Eq.refl _).symm

/-- Right unit comparison obtained from the tensor and action-unit comparisons. -/
private noncomputable def tensorRightUnitNatIso :
    tensorRight (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedTensorFunctor k C :=
  Functor.isoWhiskerRight (twoSidedTensorAssocNatIso k C)
    ((evaluation (DeligneProduct k C Cᴹᵒᵖ) (C ⥤ C)).obj
      (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      ((Functor.whiskeringLeft C C C).mapIso (twoSidedTensorUnitIso k C)) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      Functor.whiskeringLeftObjIdIso ≪≫
    Functor.rightUnitor (twoSidedTensorFunctor k C)

/-- Components of the bundled right unit comparison. -/
private theorem tensorRightUnitNatIso_hom_app (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((tensorRightUnitNatIso k C).hom.app M).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app M).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
      ((twoSidedTensorFunctor k C).obj M).map ((twoSidedTensorUnitIso k C).hom.app Z) := by
  -- Whiskering by the identity functor and the functor unitor have identity components.
  change (((twoSidedTensorAssocNatIso k C).hom.app M).app
    (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
      (((twoSidedTensorFunctor k C).obj M).map ((twoSidedTensorUnitIso k C).hom.app Z) ≫
        𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.comp_id]

/-- The right unit identity extends from one-term families to arbitrary matrix families. -/
private theorem tensorRightUnitNatIso_eq :
    tensorRightUnitNatIso k C =
      Functor.isoWhiskerRight (rightUnitorNatIso (DeligneProduct k C Cᴹᵒᵖ))
        (twoSidedTensorFunctor k C) ≪≫ Functor.leftUnitor (twoSidedTensorFunctor k C) := by
  apply Iso.ext
  apply Mat_.natTrans_ext_on_embedding
  intro P
  apply NatTrans.ext
  funext Z
  rw [tensorRightUnitNatIso_hom_app]
  -- The whiskered unitor and functor unitor evaluate to the mapped unitor and identity.
  change _ = ((twoSidedTensorFunctor k C).map (ρ_ ((Mat_.embedding _).obj P)).hom).app Z ≫ 𝟙 _
  rw [Category.comp_id]
  exact (tensorRightUnit_embedding k C P Z).symm

/-- The Deligne action tensor and unit comparisons satisfy right unit compatibility. -/
theorem twoSidedTensorFunctor_map_rightUnitor (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (ρ_ M).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app M).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
      ((twoSidedTensorFunctor k C).obj M).map ((twoSidedTensorUnitIso k C).hom.app Z) := by
  have h := congrArg (fun a ↦ (a.hom.app M).app Z) (tensorRightUnitNatIso_eq k C)
  rw [tensorRightUnitNatIso_hom_app] at h
  -- The whiskered unitor and functor unitor evaluate to the mapped unitor and identity.
  change _ = ((twoSidedTensorFunctor k C).map (ρ_ M).hom).app Z ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  exact h.symm

end TauCeti.DeligneProduct
