/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Monoidal coherence of dual comparisons

A strong monoidal functor carries the chosen right duals to canonically isomorphic right
duals. Their tensor and unit comparisons agree with those of the functor, so applying the
comparison twice yields a monoidal natural isomorphism
`doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D`.

The comparison uses the existing `CategoryTheory.Functor.mapRightDualIso` and
`CategoryTheory.Functor.mapDoubleRightDualNatIso`. No pivotal structure is assumed. In
particular, transporting a pivotal structure along a monoidal equivalence can use this
monoidal natural isomorphism directly.

The image pairings `CategoryTheory.Functor.mapExactPairing` of a composite of strong monoidal
functors are the iterated image pairings (`CategoryTheory.Functor.mapExactPairing_comp`), and the
double right dual functor carries each chosen pairing `(X, Xᘁ)` to the chosen pairing of `Xᘁᘁ`
(`TauCeti.doubleRightDualFunctor_mapExactPairing`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The image pairing of an exact pairing under a composite of strong monoidal functors is the
image under the second functor of its image pairing under the first. -/
theorem mapExactPairing_comp {E : Type*} [Category* E] [MonoidalCategory E] (F : C ⥤ D)
    [F.Monoidal] (G : D ⥤ E) [G.Monoidal] (X Y : C) [ExactPairing X Y] :
    (F ⋙ G).mapExactPairing X Y =
      @Functor.mapExactPairing _ _ _ _ _ _ G _ _ _ (F.mapExactPairing X Y) := by
  apply ExactPairing.ext_of_evaluation_eq
  rw [mapExactPairing_evaluation]
  -- The evaluation of the iterated image pairing is stated for the instance `F.mapExactPairing`,
  -- which `rw` does not find behind the objects `(F ⋙ G).obj X`.
  erw [mapExactPairing_evaluation (F := G), mapExactPairing_evaluation (F := F)]
  simp

variable (F : C ⥤ D) [F.Monoidal]

/-- The right-dual comparison at `X ⊗ Y`, followed by the mate of the tensor comparison and the
tensor-dual isomorphism, equals the image tensor-dual isomorphism followed by the inverse tensor
comparison and the tensor of the right-dual comparisons. -/
theorem mapRightDualIso_tensor (X Y : C)
    [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)]
    [HasRightDual (F.obj (X ⊗ Y))] [HasRightDual (F.obj X ⊗ F.obj Y)] :
    F.mapRightDualIso (X ⊗ Y) ≪≫ (μIso F X Y).rightAdjointMate ≪≫
        rightDualTensorIso (F.obj X) (F.obj Y) =
      F.mapIso (rightDualTensorIso X Y) ≪≫ (μIso F Yᘁ Xᘁ).symm ≪≫
        (F.mapRightDualIso Y ⊗ᵢ F.mapRightDualIso X) := by
  let p := F.mapExactPairing (X ⊗ Y) (X ⊗ Y)ᘁ
  let q := @exactPairingCongrLeft D _ _ (F.obj X ⊗ F.obj Y) (F.obj (X ⊗ Y))
    (F.obj (X ⊗ Y)ᘁ) p (μIso F X Y)
  let q₁ := F.mapExactPairing X Xᘁ
  let q₂ := F.mapExactPairing Y Yᘁ
  have h := F.rightDualIso_tensor_eq_mapIso HasRightDual.exact q q₁ q₂
    (by rw [TauCeti.exactPairingCongrLeft_evaluation, mapExactPairing_evaluation]; rfl)
    (by exact F.mapExactPairing_evaluation X Xᘁ)
    (by exact F.mapExactPairing_evaluation Y Yᘁ)
  have hComparison :
      rightDualIso p HasRightDual.exact ≪≫ (μIso F X Y).rightAdjointMate ≪≫
        rightDualIso HasRightDual.exact ExactPairing.tensor =
      F.mapIso (rightDualTensorIso X Y) ≪≫ (μIso F Yᘁ Xᘁ).symm ≪≫
        (rightDualIso q₂ HasRightDual.exact ⊗ᵢ rightDualIso q₁ HasRightDual.exact) := by
    rw [← Iso.trans_assoc, ← rightDualIso_exactPairingCongrLeft]
    rw [rightDualIso_trans]
    rw [← rightDualIso_trans q (@ExactPairing.tensor D _ _ (F.obj X) (F.obj Y)
        (F.obj Xᘁ) (F.obj Yᘁ) q₁ q₂)
      (@ExactPairing.tensor D _ _ (F.obj X) (F.obj Y)
        (F.obj X)ᘁ (F.obj Y)ᘁ HasRightDual.exact HasRightDual.exact)]
    rw [h, rightDualIso_tensor, Iso.trans_assoc, CategoryTheory.rightDualTensorIso]
  apply Iso.ext
  -- mapRightDualIso has a non-exposed body; compare components using its public mate formula.
  -- Unfold the tensor-dual comparison and the let-bound image pairings only after taking hom.
  simpa only [Iso.trans_hom, tensorIso_hom, Functor.mapRightDualIso_hom_eq_rightMate,
    ExactPairing.rightDualIso_hom, CategoryTheory.rightDualTensorIso, p, q₁, q₂] using
    congrArg Iso.hom hComparison

/-- Forward morphism form of `mapRightDualIso_tensor`: the comparison at `X ⊗ Y`, followed by
the mate of `μ` and the tensor-dual map, equals the image tensor-dual map followed by `δ` and
the tensor of the comparisons. -/
@[reassoc]
theorem mapRightDualIso_tensor_hom (X Y : C)
    [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)]
    [HasRightDual (F.obj (X ⊗ Y))] [HasRightDual (F.obj X ⊗ F.obj Y)] :
    (F.mapRightDualIso (X ⊗ Y)).hom ≫ (μ F X Y)ᘁ ≫
        (rightDualTensorIso (F.obj X) (F.obj Y)).hom =
      F.map (rightDualTensorIso X Y).hom ≫ δ F Yᘁ Xᘁ ≫
        ((F.mapRightDualIso Y).hom ⊗ₘ (F.mapRightDualIso X).hom) := by
  have h := congrArg Iso.hom (mapRightDualIso_tensor F X Y)
  simpa only [Iso.trans_hom, Iso.rightAdjointMate_hom, μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, μIso_inv, tensorIso_hom] using h

/-- Inverse morphism form of `mapRightDualIso_tensor`: the inverse tensor-dual map, followed by
the mate of `δ` and the inverse comparison at `X ⊗ Y`, equals the tensor of the inverse
comparisons followed by `μ` and the image inverse tensor-dual map. -/
@[reassoc]
theorem mapRightDualIso_tensor_inv (X Y : C)
    [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)]
    [HasRightDual (F.obj (X ⊗ Y))] [HasRightDual (F.obj X ⊗ F.obj Y)] :
    (rightDualTensorIso (F.obj X) (F.obj Y)).inv ≫ (δ F X Y)ᘁ ≫
        (F.mapRightDualIso (X ⊗ Y)).inv =
      ((F.mapRightDualIso Y).inv ⊗ₘ (F.mapRightDualIso X).inv) ≫ μ F Yᘁ Xᘁ ≫
        F.map (rightDualTensorIso X Y).inv := by
  have h := congrArg Iso.inv (mapRightDualIso_tensor F X Y)
  simpa only [Iso.trans_inv, Iso.rightAdjointMate_inv, μIso_inv, Functor.mapIso_inv,
    Iso.symm_inv, μIso_hom, tensorIso_inv, Category.assoc] using h

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The right-dual comparison at the unit, followed by the mate of `ε` and the target unit-dual
isomorphism, equals the image source unit-dual isomorphism followed by `ε⁻¹`. -/
theorem mapRightDualIso_unit :
    let := RightRigidCategory.rightDual (𝟙_ C)
    let := RightRigidCategory.rightDual (𝟙_ D)
    F.mapRightDualIso (𝟙_ C) ≪≫ (εIso F).rightAdjointMate ≪≫ TauCeti.rightDualUnitIso D =
      F.mapIso (TauCeti.rightDualUnitIso C) ≪≫ (εIso F).symm := by
  let := RightRigidCategory.rightDual (𝟙_ C)
  let := RightRigidCategory.rightDual (𝟙_ D)
  refine Iso.ext (ExactPairing.rightHom_ext (X := 𝟙_ D) ?_)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.rightAdjointMate_hom,
    εIso_hom, εIso_inv, comp_whiskerRight, Category.assoc]
  rw [TauCeti.rightDualUnitIso_hom, rightDualIso_hom_whiskerRight_evaluation,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    Functor.mapRightDualIso_hom_whiskerRight_evaluation]
  have h : ε_ (𝟙_ C) (𝟙_ C)ᘁ =
      (TauCeti.rightDualUnitIso C).hom ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    rw [TauCeti.rightDualUnitIso_hom]
    simpa only [TauCeti.ExactPairing.unit_evaluation] using
      (ExactPairing.rightDualIso_hom_whiskerRight_evaluation
        (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).symm
  rw [h, F.map_comp]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, whisker_exchange_assoc,
    ← Functor.LaxMonoidal.right_unitality_assoc]
  rw [TauCeti.ExactPairing.unit_evaluation, rightUnitor_naturality]

/-- Forward morphism form of `mapRightDualIso_unit`: the unit comparison, followed by the mate
of `ε` and the target unit-dual map, equals the image source unit-dual map followed by `η`. -/
@[reassoc]
theorem mapRightDualIso_unit_hom :
    letI := RightRigidCategory.rightDual (𝟙_ C)
    letI := RightRigidCategory.rightDual (𝟙_ D)
    (F.mapRightDualIso (𝟙_ C)).hom ≫ (ε F)ᘁ ≫ (TauCeti.rightDualUnitIso D).hom =
      F.map (TauCeti.rightDualUnitIso C).hom ≫ η F := by
  let := RightRigidCategory.rightDual (𝟙_ C)
  let := RightRigidCategory.rightDual (𝟙_ D)
  have h := congrArg Iso.hom (mapRightDualIso_unit F)
  simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.rightAdjointMate_hom, εIso_hom, εIso_inv] using h

/-- Inverse morphism form of `mapRightDualIso_unit`: the inverse target unit-dual map, followed
by the mate of `η` and the inverse unit comparison, equals `ε` followed by the image inverse
source unit-dual map. -/
@[reassoc]
theorem mapRightDualIso_unit_inv :
    letI := RightRigidCategory.rightDual (𝟙_ C)
    letI := RightRigidCategory.rightDual (𝟙_ D)
    (TauCeti.rightDualUnitIso D).inv ≫ (η F)ᘁ ≫ (F.mapRightDualIso (𝟙_ C)).inv =
      ε F ≫ F.map (TauCeti.rightDualUnitIso C).inv := by
  let := RightRigidCategory.rightDual (𝟙_ C)
  let := RightRigidCategory.rightDual (𝟙_ D)
  have h := congrArg Iso.inv (mapRightDualIso_unit F)
  simpa only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Iso.rightAdjointMate_inv, εIso_hom, εIso_inv, Category.assoc] using h

/-- The bidual comparison `F.mapDoubleRightDualIso` satisfies the monoidal unit axiom. -/
@[reassoc]
theorem mapDoubleRightDualIso_unit :
    ε F ≫ F.map (ε (TauCeti.doubleRightDualFunctor C)) ≫
      (F.mapDoubleRightDualIso (𝟙_ C)).hom =
    ε (TauCeti.doubleRightDualFunctor D) ≫
      (TauCeti.doubleRightDualFunctor D).map (ε F) := by
  let := RightRigidCategory.rightDual (𝟙_ C)
  let := RightRigidCategory.rightDual (𝟙_ D)
  have h₁ : ε F ≫ F.map (TauCeti.rightDualUnitIso C).inv ≫
      (F.mapRightDualIso (𝟙_ C)).hom =
    (TauCeti.rightDualUnitIso D).inv ≫ (η F)ᘁ := by
    rw [← Category.assoc, ← mapRightDualIso_unit_inv, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h₂ : (F.mapRightDualIso (𝟙_ C)).inv ≫
      F.map (TauCeti.rightDualUnitIso C).hom ≫ η F =
    (ε F)ᘁ ≫ (TauCeti.rightDualUnitIso D).hom := by
    rw [← mapRightDualIso_unit_hom, Iso.inv_hom_id_assoc]
  have h₃ := congrArg (fun f : (F.obj (𝟙_ C))ᘁ ⟶ 𝟙_ D ↦ fᘁ) h₂
  simp only [comp_rightAdjointMate, Category.assoc] at h₃
  rw [← Category.assoc] at h₁
  rw [TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate,
    TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
  rw [← TauCeti.rightDualUnitIso_inv, ← TauCeti.rightDualUnitIso_hom,
    ← TauCeti.rightDualUnitIso_inv, ← TauCeti.rightDualUnitIso_hom]
  rw [mapDoubleRightDualIso_hom, TauCeti.doubleRightDualFunctor_map]
  -- The preceding map and unit formulas identify the selected dual objects definitionally.
  -- Fold those objects and the component formula for the twice-applied comparison.
  change ε F ≫ F.map ((TauCeti.rightDualUnitIso C).inv ≫
      (TauCeti.rightDualUnitIso C).homᘁ) ≫
      (F.mapRightDualIso (𝟙_ C)ᘁ).hom ≫ (F.mapRightDualIso (𝟙_ C)).invᘁ =
    ((TauCeti.rightDualUnitIso D).inv ≫ (TauCeti.rightDualUnitIso D).homᘁ) ≫ (ε F)ᘁᘁ
  rw [F.map_comp]
  simp only [Category.assoc]
  rw [Functor.mapRightDualIso_hom_naturality_assoc]
  rw [← Category.assoc, ← Category.assoc, h₁, Category.assoc, h₃]

/-- Sliding the image inverse tensor-dual map past the right-dual comparison expresses it
using the tensor of the comparisons, the target inverse tensor-dual map and the mate of `δ`. -/
private theorem dual_tensor_slide (X Y : C) :
    μ F Xᘁᘁ Yᘁᘁ ≫ F.map (rightDualTensorIso Yᘁ Xᘁ).inv ≫
        (F.mapRightDualIso (Yᘁ ⊗ Xᘁ)).hom =
    ((F.mapRightDualIso Xᘁ).hom ⊗ₘ (F.mapRightDualIso Yᘁ).hom) ≫
      (rightDualTensorIso (F.obj Yᘁ) (F.obj Xᘁ)).inv ≫ (δ F Yᘁ Xᘁ)ᘁ := by
  have h := congrArg (fun f ↦ f ≫ (F.mapRightDualIso (Yᘁ ⊗ Xᘁ)).hom)
    (mapRightDualIso_tensor_inv F Yᘁ Xᘁ)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  apply (cancel_epi ((F.mapRightDualIso Xᘁ).inv ⊗ₘ
    (F.mapRightDualIso Yᘁ).inv)).1
  rw [← h]
  simp only [← Category.assoc, tensorHom_comp_tensorHom,
    Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- Taking the mate of the tensor compatibility isolates the mate of the inverse comparison
at `X ⊗ Y` in terms of the tensor of inverse comparisons and the twice-taken mate of `μ`. -/
private theorem dual_tensor_mate (X Y : C) :
    (δ F Yᘁ Xᘁ)ᘁ ≫ (F.map (rightDualTensorIso X Y).hom)ᘁ ≫
      (F.mapRightDualIso (X ⊗ Y)).invᘁ =
    ((F.mapRightDualIso Y).inv ⊗ₘ (F.mapRightDualIso X).inv)ᘁ ≫
      (rightDualTensorIso (F.obj X) (F.obj Y)).homᘁ ≫ (μ F X Y)ᘁᘁ := by
  have h := congrArg (fun f ↦ (F.mapRightDualIso (X ⊗ Y)).inv ≫ f)
    (mapRightDualIso_tensor_hom F X Y)
  simp only [Iso.inv_hom_id_assoc] at h
  have hMate := congrArg (fun f : (F.obj (X ⊗ Y))ᘁ ⟶ (F.obj Y)ᘁ ⊗ (F.obj X)ᘁ ↦ fᘁ) h
  simp only [comp_rightAdjointMate, Category.assoc] at hMate
  have hi : ((F.mapRightDualIso Y).hom ⊗ₘ (F.mapRightDualIso X).hom)ᘁ ≫
      ((F.mapRightDualIso Y).inv ⊗ₘ (F.mapRightDualIso X).inv)ᘁ = 𝟙 _ := by
    simpa only [Iso.rightAdjointMate_hom, Iso.rightAdjointMate_inv,
      tensorIso_hom, tensorIso_inv] using
      ((F.mapRightDualIso Y ⊗ᵢ F.mapRightDualIso X).rightAdjointMate).hom_inv_id
  apply (cancel_epi ((F.mapRightDualIso Y ⊗ᵢ F.mapRightDualIso X).rightAdjointMate).hom).1
  simp only [Iso.rightAdjointMate_hom, tensorIso_hom]
  rw [← hMate]
  simp only [← Category.assoc, hi, Category.id_comp]

/-- The inverse tensor-dual map is natural in the inverse right-dual comparison morphisms. -/
@[reassoc]
private theorem dual_tensor_inverse_naturality (X Y : C) :
    (rightDualTensorIso (F.obj Yᘁ) (F.obj Xᘁ)).inv ≫
        ((F.mapRightDualIso Y).inv ⊗ₘ (F.mapRightDualIso X).inv)ᘁ =
    ((F.mapRightDualIso X).invᘁ ⊗ₘ (F.mapRightDualIso Y).invᘁ) ≫
      (rightDualTensorIso (F.obj Y)ᘁ (F.obj X)ᘁ).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact TauCeti.rightDualTensorIso_hom_naturality
    (F.mapRightDualIso Y).inv (F.mapRightDualIso X).inv

/-- The bidual comparison `F.mapDoubleRightDualIso` satisfies the monoidal tensor axiom. -/
@[reassoc]
theorem mapDoubleRightDualIso_tensor (X Y : C) :
    μ F ((TauCeti.doubleRightDualFunctor C).obj X)
        ((TauCeti.doubleRightDualFunctor C).obj Y) ≫
      F.map (μ (TauCeti.doubleRightDualFunctor C) X Y) ≫
        (F.mapDoubleRightDualIso (X ⊗ Y)).hom =
    ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
      μ (TauCeti.doubleRightDualFunctor D) (F.obj X) (F.obj Y) ≫
        (TauCeti.doubleRightDualFunctor D).map (μ F X Y) := by
  rw [TauCeti.doubleRightDualFunctor_μ, TauCeti.doubleRightDualFunctor_μ,
    TauCeti.doubleRightDualFunctor_map]
  -- Fold the selected double-dual objects after rewriting the functor tensor and map formulas.
  change μ F Xᘁᘁ Yᘁᘁ ≫
      F.map ((rightDualTensorIso Yᘁ Xᘁ).inv ≫ (rightDualTensorIso X Y).homᘁ) ≫
        (F.mapDoubleRightDualIso (X ⊗ Y)).hom =
    ((F.mapDoubleRightDualIso X).hom ⊗ₘ (F.mapDoubleRightDualIso Y).hom) ≫
      ((rightDualTensorIso (F.obj Y)ᘁ (F.obj X)ᘁ).inv ≫
        (rightDualTensorIso (F.obj X) (F.obj Y)).homᘁ) ≫ (μ F X Y)ᘁᘁ
  rw [F.map_comp]
  simp only [Functor.mapDoubleRightDualIso_hom, Category.assoc]
  rw [Functor.mapRightDualIso_hom_naturality_assoc]
  have hs := dual_tensor_slide F X Y
  rw [← Category.assoc] at hs
  rw [← Category.assoc, ← Category.assoc, hs, Category.assoc]
  simp only [Category.assoc]
  rw [dual_tensor_mate, dual_tensor_inverse_naturality_assoc]
  rw [← Category.assoc, tensorHom_comp_tensorHom]

/-- The natural isomorphism `F.mapDoubleRightDualNatIso` is monoidal. -/
instance mapDoubleRightDualNatIso_hom_isMonoidal : F.mapDoubleRightDualNatIso.hom.IsMonoidal where
  unit := by
    simp only [comp_ε, Functor.mapDoubleRightDualNatIso_hom_app]
    -- comp_ε gives a left-associated composite; the unit law is right-associated.
    -- Its component objects are definitionally the selected double duals.
    exact (Category.assoc _ _ _).trans (mapDoubleRightDualIso_unit F)
  tensor X Y := by
    simp only [comp_μ, Functor.mapDoubleRightDualNatIso_hom_app]
    -- comp_μ gives a left-associated composite; the tensor law is right-associated.
    -- Its component objects are definitionally the selected double duals.
    exact (Category.assoc _ _ _).trans (mapDoubleRightDualIso_tensor F X Y)

end CategoryTheory.Functor

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The image under the double right dual functor of the chosen pairing `(X, Xᘁ)` is the chosen
pairing `(Xᘁᘁ, Xᘁᘁᘁ)`. -/
theorem doubleRightDualFunctor_mapExactPairing (X : C) :
    (doubleRightDualFunctor C).mapExactPairing X Xᘁ =
      HasRightDual.exact (X := (doubleRightDualFunctor C).obj X) := by
  apply ExactPairing.ext_of_evaluation_eq
  rw [Functor.mapExactPairing_evaluation, ← Category.assoc,
    doubleRightDualFunctor_μ_comp_map_evaluation]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Functor.Monoidal.ε_η _)).trans (Category.comp_id _))

end TauCeti
