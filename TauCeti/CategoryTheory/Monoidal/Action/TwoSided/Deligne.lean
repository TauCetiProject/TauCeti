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
import all TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Basic
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Coherence
import all TauCeti.CategoryTheory.Monoidal.Action.TwoSided.LinearTensor

/-!
# Tensor comparison for arbitrary Deligne-product objects

Extend the two-sided tensor comparison to finite matrix families, naturally in
both matrix families and the acted-on object. The complete monoidal action
additionally requires the pentagon identity; both unit identities are proved here.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Example 7.9.14.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace TauCeti.DeligneProduct

universe u

variable (k : Type u) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

local instance : HasFiniteBiproducts (C ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Evaluation of the Deligne extension is the biproduct of its pure summands. -/
noncomputable def twoSidedTensorPointwiseIso (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).obj M).obj Z ≅
      ⨁ fun i ↦ ((twoSidedLinearTensorFunctor k C).obj (M.X i)).obj Z := by
  dsimp only [twoSidedTensorFunctor]
  rw [lift_obj]
  exact ((evaluation C C).obj Z).mapBiproduct _

/-- Every finite-family two-sided endofunctor is additive in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Additive := by
  dsimp only [twoSidedTensorFunctor]
  rw [lift_obj]
  change (⨁ fun i ↦ tensorRight (unmop (M.X i).snd) ⋙ tensorLeft (M.X i).fst).Additive
  infer_instance

/-- The Deligne extension is the biproduct of its linear tensor summand functors. -/
noncomputable def twoSidedTensorSummandsIso (M : DeligneProduct k C Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj M ≅
      ⨁ fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i) := by
  dsimp only [twoSidedTensorFunctor]
  rw [lift_obj]
  exact Iso.refl _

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
  change (tensorLeft M ⋙ twoSidedTensorFunctor k C).Additive
  infer_instance
private instance : (tensorComparisonTarget k C).Additive := by
  dsimp only [tensorComparisonTarget]
  infer_instance
private instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((tensorComparisonTarget k C).obj M).Additive := by
  change (twoSidedTensorFunctor k C ⋙
    (Functor.whiskeringRight C C C).obj ((twoSidedTensorFunctor k C).obj M)).Additive
  infer_instance
/-- Restrict the Deligne extension to one-term linear tensor families. -/
private noncomputable def tensorEmbeddingIso :
    Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedLinearTensorFunctor k C := by
  change Mat_.embedding _ ⋙ Mat_.lift (LinearTensor.lift k (twoSidedTensorBifunctor C)) ≅ _
  refine Mat_.embeddingLiftIso _ ≪≫ NatIso.ofComponents (fun P ↦ ?_) ?_
  · exact Iso.refl _
  · intro P Q f
    change (LinearTensor.lift k (twoSidedTensorBifunctor C)).map f ≫ 𝟙 _ =
      𝟙 _ ≫ (LinearTensor.lift k (twoSidedTensorBifunctor C)).map f
    simp only [Category.comp_id, Category.id_comp]

open scoped MonoidalLeftAction
/-- Use the complete pure action while transporting its associativity comparison. -/
noncomputable local instance : MonoidalLeftAction (LinearTensor k C Cᴹᵒᵖ) C :=
  twoSidedLinearTensorAction k C


/-- Curried tensorator of the strong monoidal matrix embedding. -/
private noncomputable def embeddingTensorNatIso :
    Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) ≅
        curriedTensor (LinearTensor k C Cᴹᵒᵖ) ⋙
          (Functor.whiskeringRight _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) :=
  NatIso.ofComponents
    (fun P ↦ Functor.Monoidal.commTensorLeft (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) P)
    (fun f ↦ by
    apply NatTrans.ext
    funext Q
    change (Mat_.embedding _).map f ▷ (Mat_.embedding _).obj Q ≫
      Functor.LaxMonoidal.μ (Mat_.embedding _) _ Q =
        Functor.LaxMonoidal.μ (Mat_.embedding _) _ Q ≫ (Mat_.embedding _).map (f ▷ Q)
    simpa only [Functor.Monoidal.μIso_hom] using
      Functor.LaxMonoidal.μ_natural_left (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) f Q)


/-- Transport the pure comparison along the monoidal embedding and its restriction. -/
private noncomputable def tensorComparisonPureNatIso :
    (Mat_.embedding _ ⋙ curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ))) ⋙
        (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C) ≅
      (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C) ⋙
        Functor.whiskeringRight C C C ⋙
          (Functor.whiskeringLeft _ _ _).obj
            (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C) :=
  Functor.isoWhiskerRight (embeddingTensorNatIso k C)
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


/-- The Deligne two-sided tensor comparison, natural in both matrix families and the
acted-on object. Both unit identities hold; the pentagon remains to be proved. -/
noncomputable def twoSidedTensorAssocNatIso :
    curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C) ≅
        twoSidedTensorFunctor k C ⋙ Functor.whiskeringRight C C C ⋙
          (Functor.whiskeringLeft _ _ _).obj (twoSidedTensorFunctor k C) := by
  change tensorComparisonSource k C ≅ tensorComparisonTarget k C
  apply Mat_.natIsoOfEmbeddingBifunctor
  exact tensorComparisonPureNatIso k C

/-- The Deligne unit comparison is the restricted pure action unit comparison. -/
private theorem tensorEmbeddingIso_unit :
    twoSidedTensorUnitIso C k =
      (tensorEmbeddingIso k C).app (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ≪≫
        MonoidalLeftAction.actionUnitNatIso (LinearTensor k C Cᴹᵒᵖ) C := by
  apply Iso.ext
  apply NatTrans.ext
  funext Z
  rfl


/-- On one-term families, the comparison is the transported pure comparison. -/
private theorem tensorComparison_hom_app_embedding (P Q : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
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
  -- Retype the functor associators as identity morphisms before simplification.
  change (((twoSidedTensorFunctor k C).map (Functor.LaxMonoidal.μ (Mat_.embedding _) P Q)).app Z ≫
    (𝟙 _ ≫ (𝟙 _ ≫ (((tensorEmbeddingIso k C).app (P ⊗ Q)).hom.app Z ≫ ((αₗ P Q Z).hom ≫
    (((tensorEmbeddingIso k C).app P).inv.app (Q ⊙ₗ Z : C) ≫ ((twoSidedTensorFunctor k C).obj
    ((Mat_.embedding _).obj P)).map (((tensorEmbeddingIso k C).app Q).inv.app Z))))))) = _
  simp only [Category.id_comp]


omit [HasFiniteBiproducts C] in
/-- Unit compatibility of the strong monoidal matrix embedding. -/
private theorem embedding_leftUnitality
    (P : LinearTensor k C Cᴹᵒᵖ) : (λ_ ((Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).obj P)).hom =
      Functor.LaxMonoidal.μ (Mat_.embedding _) (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) P ≫
        (Mat_.embedding _).map (λ_ P).hom := by
  have h := Functor.LaxMonoidal.left_unitality
    (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) P
  have hε : Functor.LaxMonoidal.ε (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) ▷
      (Mat_.embedding _).obj P =
        𝟙 ((Mat_.embedding _).obj (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ⊗
          (Mat_.embedding _).obj P) := by
    change 𝟙 ((Mat_.embedding _).obj (𝟙_ (LinearTensor k C Cᴹᵒᵖ))) ▷
      (Mat_.embedding _).obj P = _
    exact id_whiskerRight _ _
  erw [hε, Category.id_comp] at h
  exact h

omit [HasFiniteBiproducts C] in
/-- Unit compatibility of the strong monoidal matrix embedding. -/
private theorem embedding_rightUnitality
    (P : LinearTensor k C Cᴹᵒᵖ) : (ρ_ ((Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).obj P)).hom =
      Functor.LaxMonoidal.μ (Mat_.embedding _) P (𝟙_ (LinearTensor k C Cᴹᵒᵖ)) ≫
        (Mat_.embedding _).map (ρ_ P).hom := by
  have h := Functor.LaxMonoidal.right_unitality
    (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) P
  have hε : (Mat_.embedding _).obj P ◁
      Functor.LaxMonoidal.ε (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) =
        𝟙 ((Mat_.embedding _).obj P ⊗
          (Mat_.embedding _).obj (𝟙_ (LinearTensor k C Cᴹᵒᵖ))) := by
    change (Mat_.embedding _).obj P ◁
      𝟙 ((Mat_.embedding _).obj (𝟙_ (LinearTensor k C Cᴹᵒᵖ))) = _
    exact whiskerLeft_id _ _
  erw [hε, Category.id_comp] at h
  exact h

/-- Left unit compatibility on one-term families. -/
private theorem tensorLeftUnit_embedding (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (λ_ ((Mat_.embedding _).obj P)).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app
        ((Mat_.embedding _).obj P)).app Z ≫
          (twoSidedTensorUnitIso C k).hom.app
            (((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).obj Z) := by
  let I := 𝟙_ (LinearTensor k C Cᴹᵒᵖ)
  let E := Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)
  let F := twoSidedTensorFunctor k C
  let L := twoSidedLinearTensorFunctor k C
  let ε := tensorEmbeddingIso k C
  have hE := embedding_leftUnitality k C P
  have hn := ((ε).hom.app
    I).naturality
      (((ε).app P).inv.app Z)
  have hu := (MonoidalLeftAction.actionUnitNatIso (LinearTensor k C Cᴹᵒᵖ) C).hom.naturality
    (((ε).app P).inv.app Z)
  have hp : ((L).map (λ_ P).hom).app Z =
      (αₗ I P Z).hom ≫ (λₗ[LinearTensor k C Cᴹᵒᵖ] (P ⊙ₗ Z : C)).hom :=
    MonoidalLeftAction.leftUnitor_actionHom P Z
  have he := congrArg (fun t ↦ t.app Z)
    ((ε).hom.naturality (λ_ P).hom)
  -- The matrix unit and embedded unit are semireducible aliases.
  erw [hE, Functor.map_comp, NatTrans.comp_app]
  change _ = (((twoSidedTensorAssocNatIso k C).hom.app (E.obj I)).app (E.obj P)).app Z ≫ _
  erw [tensorComparison_hom_app_embedding, tensorEmbeddingIso_unit]
  change ((F).map (Functor.LaxMonoidal.μ E I P)).app Z ≫ ((F).map (E.map (λ_ P).hom)).app Z =
    (((F).map (Functor.LaxMonoidal.μ E I P)).app Z ≫ ((ε).app (I ⊗ P)).hom.app Z ≫ (αₗ I P Z).hom
    ≫ ((ε).app I).inv.app (P ⊙ₗ Z : C) ≫ ((F).obj (E.obj I)).map (((ε).app P).inv.app Z)) ≫
    ((ε).app I).hom.app (((F).obj (E.obj P)).obj Z) ≫ (λₗ[LinearTensor k C Cᴹᵒᵖ] (((F).obj (E.obj
    P)).obj Z)).hom
  simp only [Category.assoc]
  change ((F).obj (E.obj I)).map (((ε).app P).inv.app Z) ≫ ((ε).app I).hom.app (((F).obj (E.obj
    P)).obj Z) = ((ε).app I).hom.app (P ⊙ₗ Z : C) ≫ ((L).obj I).map (((ε).app P).inv.app Z) at hn
  change ((L).obj I).map (((ε).app P).inv.app Z) ≫ (λₗ[LinearTensor k C Cᴹᵒᵖ] (((F).obj (E.obj
    P)).obj Z)).hom = (λₗ[LinearTensor k C Cᴹᵒᵖ] (P ⊙ₗ Z : C)).hom ≫ ((ε).app P).inv.app Z at hu
  change ((F).map (E.map (λ_ P).hom)).app Z ≫ ((ε).app P).hom.app Z = ((ε).app ((𝟙_ (LinearTensor
    k C Cᴹᵒᵖ)) ⊗ P)).hom.app Z ≫ ((L).map (λ_ P).hom).app Z at he
  rw [reassoc_of% hn]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [hu, ← reassoc_of% hp, ← reassoc_of% he]
  erw [Iso.hom_inv_id_app, Category.comp_id]

/-- Left unit comparison obtained from the tensor and action-unit comparisons. -/
private noncomputable def tensorLeftUnitNatIso :
    tensorLeft (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedTensorFunctor k C :=
  (twoSidedTensorAssocNatIso k C).app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      ((Functor.whiskeringRight C C C).mapIso (twoSidedTensorUnitIso C k)) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      Functor.whiskeringRightObjIdIso ≪≫
    Functor.rightUnitor (twoSidedTensorFunctor k C)

/-- Components of the bundled left unit comparison. -/
private theorem tensorLeftUnitNatIso_hom_app (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((tensorLeftUnitNatIso k C).hom.app M).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app M).app Z ≫
        (twoSidedTensorUnitIso C k).hom.app (((twoSidedTensorFunctor k C).obj M).obj Z) := by
  change (((twoSidedTensorAssocNatIso k C).hom.app
    (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app M).app Z ≫
      ((twoSidedTensorUnitIso C k).hom.app (((twoSidedTensorFunctor k C).obj M).obj Z) ≫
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
  change _ = ((twoSidedTensorFunctor k C).map (λ_ ((Mat_.embedding _).obj P)).hom).app Z ≫ 𝟙 _
  rw [Category.comp_id]
  exact (tensorLeftUnit_embedding k C P Z).symm

/-- The Deligne action tensor and unit comparisons satisfy left unit compatibility. -/
theorem twoSidedTensorFunctor_map_leftUnitor (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (λ_ M).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app M).app Z ≫
        (twoSidedTensorUnitIso C k).hom.app (((twoSidedTensorFunctor k C).obj M).obj Z) := by
  have h := congrArg (fun a ↦ (a.hom.app M).app Z) (tensorLeftUnitNatIso_eq k C)
  rw [tensorLeftUnitNatIso_hom_app] at h
  change _ = ((twoSidedTensorFunctor k C).map (λ_ M).hom).app Z ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  exact h.symm

/-- Right unit compatibility on one-term families. -/
private theorem tensorRightUnit_embedding (P : LinearTensor k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (ρ_ ((Mat_.embedding _).obj P)).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app ((Mat_.embedding _).obj P)).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
          ((twoSidedTensorFunctor k C).obj ((Mat_.embedding _).obj P)).map
            ((twoSidedTensorUnitIso C k).hom.app Z) := by
  let I := 𝟙_ (LinearTensor k C Cᴹᵒᵖ)
  let E := Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)
  let F := twoSidedTensorFunctor k C
  let L := twoSidedLinearTensorFunctor k C
  let ε := tensorEmbeddingIso k C
  have hE := embedding_rightUnitality k C P
  have hn := ((ε).inv.app P).naturality
    ((MonoidalLeftAction.actionUnitNatIso (LinearTensor k C Cᴹᵒᵖ) C).hom.app Z)
  have hp : ((L).map (ρ_ P).hom).app Z =
      (αₗ P I Z).hom ≫
        P ⊴ₗ (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom :=
    MonoidalLeftAction.rightUnitor_actionHom P Z
  have he := congrArg (fun t ↦ t.app Z)
    ((ε).hom.naturality (ρ_ P).hom)
  -- The matrix unit and embedded unit are semireducible aliases.
  erw [hE, Functor.map_comp, NatTrans.comp_app]
  change _ = (((twoSidedTensorAssocNatIso k C).hom.app (E.obj P)).app (E.obj I)).app Z ≫ _
  erw [tensorComparison_hom_app_embedding, tensorEmbeddingIso_unit]
  change ((F).map (Functor.LaxMonoidal.μ E P I)).app Z ≫ ((F).map (E.map (ρ_ P).hom)).app Z =
    (((F).map (Functor.LaxMonoidal.μ E P I)).app Z ≫ ((ε).app (P ⊗ 𝟙_ (LinearTensor k C
    Cᴹᵒᵖ))).hom.app Z ≫ (αₗ P I Z).hom ≫ ((ε).app P).inv.app (I ⊙ₗ Z : C) ≫ ((F).obj (E.obj
    P)).map (((ε).app I).inv.app Z)) ≫ ((F).obj (E.obj P)).map (((ε).app I).hom.app Z ≫
    (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom)
  simp only [Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app]
  -- The pure action functor and linear tensor functor are semireducible aliases.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  change ((L).obj P).map (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom ≫ ((ε).app P).inv.app Z = ((ε).app
    P).inv.app (I ⊙ₗ Z : C) ≫ ((F).obj (E.obj P)).map (λₗ[LinearTensor k C Cᴹᵒᵖ] Z).hom at hn
  change ((L).map (ρ_ P).hom).app Z = (αₗ P I Z).hom ≫ ((L).obj P).map (λₗ[LinearTensor k C Cᴹᵒᵖ]
    Z).hom at hp
  change ((F).map (E.map (ρ_ P).hom)).app Z ≫ ((ε).app P).hom.app Z = ((ε).app (P ⊗ 𝟙_
    (LinearTensor k C Cᴹᵒᵖ))).hom.app Z ≫ ((L).map (ρ_ P).hom).app Z at he
  rw [← hn, ← reassoc_of% hp, ← reassoc_of% he]
  erw [Iso.hom_inv_id_app, Category.comp_id]

/-- Right unit comparison obtained from the tensor and action-unit comparisons. -/
private noncomputable def tensorRightUnitNatIso :
    tensorRight (𝟙_ (DeligneProduct k C Cᴹᵒᵖ)) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedTensorFunctor k C :=
  Functor.isoWhiskerRight (twoSidedTensorAssocNatIso k C)
    ((evaluation (DeligneProduct k C Cᴹᵒᵖ) (C ⥤ C)).obj
      (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      ((Functor.whiskeringLeft C C C).mapIso (twoSidedTensorUnitIso C k)) ≪≫
    Functor.isoWhiskerLeft (twoSidedTensorFunctor k C)
      Functor.whiskeringLeftObjIdIso ≪≫
    Functor.rightUnitor (twoSidedTensorFunctor k C)

/-- Components of the bundled right unit comparison. -/
private theorem tensorRightUnitNatIso_hom_app (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((tensorRightUnitNatIso k C).hom.app M).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app M).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
      ((twoSidedTensorFunctor k C).obj M).map ((twoSidedTensorUnitIso C k).hom.app Z) := by
  change (((twoSidedTensorAssocNatIso k C).hom.app M).app
    (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
      (((twoSidedTensorFunctor k C).obj M).map ((twoSidedTensorUnitIso C k).hom.app Z) ≫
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
  change _ = ((twoSidedTensorFunctor k C).map (ρ_ ((Mat_.embedding _).obj P)).hom).app Z ≫ 𝟙 _
  rw [Category.comp_id]
  exact (tensorRightUnit_embedding k C P Z).symm

/-- The Deligne action tensor and unit comparisons satisfy right unit compatibility. -/
theorem twoSidedTensorFunctor_map_rightUnitor (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).map (ρ_ M).hom).app Z =
      (((twoSidedTensorAssocNatIso k C).hom.app M).app
        (𝟙_ (DeligneProduct k C Cᴹᵒᵖ))).app Z ≫
      ((twoSidedTensorFunctor k C).obj M).map ((twoSidedTensorUnitIso C k).hom.app Z) := by
  have h := congrArg (fun a ↦ (a.hom.app M).app Z) (tensorRightUnitNatIso_eq k C)
  rw [tensorRightUnitNatIso_hom_app] at h
  change _ = ((twoSidedTensorFunctor k C).map (ρ_ M).hom).app Z ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  exact h.symm

end TauCeti.DeligneProduct
