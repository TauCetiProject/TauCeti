/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Subcategory
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Triangulated
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-!
# The derived monoidal structure

The K-flat subcategory inherits the tensor product and Koszul braiding of complexes.
When its inclusion defines a left derivability structure, the universal derived counit
induces `TauCeti.derivedTensorBraiding` directly from the braiding of complexes.
When the inclusion induces an equivalence after localization, Mathlib's
`LocalizedMonoidal` gives the derived category a monoidal structure with the unit
placed in degree zero. If the inclusion also defines a left derivability structure,
restricting the derived counit to pairs of K-flat complexes identifies the resulting
product with `TauCeti.derivedTensor`. The unitors and braiding agree under
`TauCeti.derivedTensorIso`. On K-flat representatives the localized associator
is induced by the complex associator (`TauCeti.derivedTensorIso_associator`).
The comparison transports the shift comparisons and exactness in each variable
to the localized tensor product. The two comparisons commute up to the Koszul sign
`(-1)^(m*n)` for shifts by `m` and `n`, and `TauCeti.derivedTensorIso` respects both.
Maps in either fixed factor commute with these shifts, and whiskering is additive
in both variables.
The derived instances are available with
`open scoped TauCeti`.

## References

* [The Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
  for the derived tensor product of modules.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped MonoidalCategory

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ W X Y Z : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

open CochainComplex CochainComplex.KFlat Localization MonoidalCategory

namespace TauCeti

variable [HasDerivedCategory C] [(localizerMorphism C).IsLocalizedEquivalence]

local notation "L" => ι C ⋙ DerivedCategory.Q
local notation "W" => KFlat.quasiIso C
-- The K-flat tensor unit is the stalk of the original unit, so its image under L
-- is definitionally the chosen unit in the derived category.
local notation "ε" =>
  (Iso.refl (CategoryTheory.Functor.obj (DerivedCategory.singleFunctor C 0) (𝟙_ C)))

/-- The monoidal structure on the derived category computed on K-flat models. -/
scoped instance derivedMonoidalCategory [BraidedCategory C] :
    MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal L W ε))

/-- The Koszul braiding descends along the localization of K-flat complexes. -/
scoped instance derivedBraidedCategory [BraidedCategory C] :
    BraidedCategory (DerivedCategory C) :=
  inferInstanceAs (BraidedCategory (LocalizedMonoidal L W ε))

/-- Symmetry of the original braiding gives symmetry on the derived category. -/
scoped instance derivedSymmetricCategory [SymmetricCategory C] :
    SymmetricCategory (DerivedCategory C) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal L W ε))

variable [BraidedCategory C]

/-- The unit of the localized monoidal structure is the original unit in degree zero. -/
lemma tensorUnit_eq_singleFunctor_obj :
    𝟙_ (DerivedCategory C) = (DerivedCategory.singleFunctor C 0).obj (𝟙_ C) := (rfl)

/-- Localizing K-flat models preserves tensor products and the Koszul braiding. -/
scoped instance ιCompQBraided : (ι C ⋙ DerivedCategory.Q).Braided :=
  inferInstanceAs (Monoidal.toMonoidalCategory L W ε).Braided

/-- Localization takes the unit in degree zero to the chosen unit by the identity. -/
@[simp]
lemma ι_comp_Q_ε : LaxMonoidal.ε (L) = 𝟙 _ := (rfl)

/-- The inverse unit comparison for localization of K-flat complexes is the identity. -/
@[simp]
lemma ι_comp_Q_η : OplaxMonoidal.η (L) = 𝟙 _ := (rfl)

variable [(localizerMorphism C).IsLeftDerivabilityStructure]

private def modelCounit :
    (((whiskeringLeft₂ (DerivedCategory C)).obj L).obj L).obj (derivedTensor C) ⟶
      curriedTensor (KFlat C) ⋙ (whiskeringRight _ _ _).obj L :=
  (((whiskeringLeft₂ (DerivedCategory C)).obj (ι C)).obj (ι C)).map (derivedTensorCounit C)

private instance : IsIso (modelCounit C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro P
  rw [NatTrans.isIso_iff_isIso_app]
  intro R
  exact inferInstanceAs (IsIso (((derivedTensorCounit C).app P.obj).app R.obj))

private local instance : Lifting₂ L L W W
    (curriedTensor (KFlat C) ⋙ (whiskeringRight _ _ _).obj L) (derivedTensor C) :=
  ⟨asIso (modelCounit C)⟩

private local instance : Lifting₂ L L W W
    (curriedTensor (KFlat C) ⋙ (whiskeringRight _ _ _).obj L)
    (curriedTensor (DerivedCategory C)) :=
  ⟨Monoidal.tensorBifunctorIso L W ε⟩

/-- Comparison of the left derived bifunctor with the localized tensor product. -/
def derivedTensorIso : derivedTensor C ≅ curriedTensor (DerivedCategory C) :=
  lift₂NatIso L L W W _ _ _ _ (Iso.refl
    (curriedTensor (KFlat C) ⋙ (whiskeringRight _ _ _).obj L))

-- Explicit flipped functors let typeclass inference find their shift comparisons.
/-- The comparison with localized tensoring in the first variable. -/
def derivedTensorFlipIso : (derivedTensor C).flip ≅ (curriedTensor (DerivedCategory C)).flip :=
  (flipFunctor _ _ _).mapIso (derivedTensorIso C)

open Functor.LaxMonoidal Functor.OplaxMonoidal DerivedCategory

variable {C}

@[simp]
lemma _root_.DerivedCategory.derivedTensorFlipIso_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorFlipIso C).hom.app X).app Y = ((derivedTensorIso C).hom.app Y).app X := by
  simp [derivedTensorFlipIso]

@[simp]
lemma _root_.DerivedCategory.derivedTensorFlipIso_inv_app_app (X Y : DerivedCategory C) :
    ((derivedTensorFlipIso C).inv.app X).app Y = ((derivedTensorIso C).inv.app Y).app X := by
  simp [derivedTensorFlipIso]

/-- On models the comparison followed by the tensorator is the universal counit. -/
@[reassoc (attr := simp)]
lemma derivedTensorIso_hom_app_app_comp_μ (P R : KFlat C) :
    ((derivedTensorIso C).hom.app (DerivedCategory.Q.obj P.obj)).app
      (DerivedCategory.Q.obj R.obj) ≫ μ L P R =
      ((derivedTensorCounit C).app P.obj).app R.obj := by
  -- The lifting formula is stated on the composite localization of K-flat models.
  suffices ((derivedTensorIso C).hom.app ((L).obj P)).app ((L).obj R) ≫ μ L P R =
      ((derivedTensorCounit C).app P.obj).app R.obj from this
  rw [derivedTensorIso, lift₂NatIso_hom, lift₂NatTrans_app_app]
  dsimp only [Iso.refl_hom, NatTrans.id_app]
  rw [Category.id_comp, Category.assoc]
  exact (congrArg (((derivedTensorCounit C).app P.obj).app R.obj ≫ ·)
    (Monoidal.μ L W ε P R).inv_hom_id).trans (Category.comp_id _)

/-- The inverse comparison followed by the derived counit recovers the tensorator. -/
@[reassoc (attr := simp)]
lemma derivedTensorIso_inv_app_app_comp_counit (P R : KFlat C) :
    ((derivedTensorIso C).inv.app (DerivedCategory.Q.obj P.obj)).app (DerivedCategory.Q.obj R.obj) ≫
      ((derivedTensorCounit C).app P.obj).app R.obj = μ L P R := by
  rw [← derivedTensorIso_hom_app_app_comp_μ P R, Iso.inv_hom_id_app_app_assoc]

private lemma derivedTensorBraiding_eq :
    derivedTensorBraiding C = derivedTensorIso C ≪≫ BraidedCategory.curriedBraidingNatIso _ ≪≫
      (derivedTensorFlipIso C).symm := by
  apply Iso.ext
  refine natTrans₂_ext L L W W fun P R ↦ ?_
  rw [← cancel_mono (((derivedTensorCounit C).app R.obj).app P.obj)]
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, derivedTensorBraiding_hom_app_app_comp_counit,
    Iso.trans_hom, NatTrans.comp_app, BraidedCategory.curriedBraidingNatIso_hom_app_app,
    Iso.symm_hom, derivedTensorFlipIso_inv_app_app, Category.assoc,
    derivedTensorIso_inv_app_app_comp_counit]
  rw [← derivedTensorIso_hom_app_app_comp_μ P R, Category.assoc]
  have h := LaxBraided.braided (F := L) P R
  simp only [Functor.comp_map, Functor.map_braiding, ObjectProperty.ι_δ, ObjectProperty.ι_μ,
    Functor.comp_obj, ObjectProperty.ι_obj, Category.id_comp, Category.comp_id] at h
  rw [h]

/-- `derivedTensorIso` identifies the derived braiding with the braiding
of the localized tensor product. -/
@[reassoc]
lemma _root_.DerivedCategory.derivedTensorBraiding_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorBraiding C).hom.app X).app Y =
      ((derivedTensorIso C).hom.app X).app Y ≫ (β_ X Y).hom ≫
        ((derivedTensorIso C).inv.app Y).app X := by
  simp [derivedTensorBraiding_eq]

/-- `derivedTensorIso` identifies the inverse derived braiding with the inverse braiding
of the localized tensor product. -/
@[reassoc]
lemma _root_.DerivedCategory.derivedTensorBraiding_inv_app_app (X Y : DerivedCategory C) :
    ((derivedTensorBraiding C).inv.app X).app Y =
      ((derivedTensorIso C).hom.app Y).app X ≫ (β_ X Y).inv ≫
        ((derivedTensorIso C).inv.app X).app Y := by
  simp [derivedTensorBraiding_eq]

/-- The localized associator on three K-flat representatives, followed by the
right-associated model comparison, is induced by the complex associator. -/
@[reassoc]
lemma derivedTensorIso_associator (P R S : KFlat C) :
    ((derivedTensorIso C).hom.app (((L).obj P) ⊗ ((L).obj R))).app ((L).obj S) ≫
      (α_ ((L).obj P) ((L).obj R) ((L).obj S)).hom ≫
      ((L).obj P) ◁ μ L R S ≫ μ L P (R ⊗ S) =
    ((derivedTensor C).map (μ L P R)).app ((L).obj S) ≫
      ((derivedTensorCounit C).app (P ⊗ R).obj).app S.obj ≫
        DerivedCategory.Q.map (α_ P.obj R.obj S.obj).hom := by
  rw [← LaxMonoidal.associativity, ← derivedTensorIso_hom_app_app_comp_μ (P ⊗ R) S]
  have h := NatTrans.congr_app ((derivedTensorIso C).hom.naturality (μ L P R)) ((L).obj S)
  rw [NatTrans.comp_app, NatTrans.comp_app, curriedTensor_map_app] at h
  rw [← Category.assoc, ← h]
  simp [Functor.comp_map, ObjectProperty.associator_def]

/-- The localized left unit constraint agrees with the derived left unitor. -/
@[reassoc (attr := simp)]
lemma _root_.DerivedCategory.derivedTensorIso_leftUnitor (X : DerivedCategory C) :
    ((derivedTensorIso C).hom.app (𝟙_ (DerivedCategory C))).app X ≫ (λ_ X).hom =
      (derivedTensorLeftUnitor C).hom.app X := by
  suffices (derivedTensorIso C).hom.app (𝟙_ (DerivedCategory C)) ≫
      (leftUnitorNatIso _).hom = (derivedTensorLeftUnitor C).hom by
    simpa only [NatTrans.comp_app, leftUnitorNatIso_hom_app] using NatTrans.congr_app this X
  apply Localization.natTrans_ext L W
  intro P
  rw [NatTrans.comp_app, leftUnitorNatIso_hom_app]
  rw [LaxMonoidal.left_unitality (L), ι_comp_Q_ε C, id_whiskerRight,
    Category.id_comp, Functor.comp_map, Functor.Monoidal.map_leftUnitor]
  simp only [ObjectProperty.ι_δ, ObjectProperty.ι_η, ObjectProperty.ι_obj,
    id_whiskerRight, Category.id_comp]
  exact (derivedTensorIso_hom_app_app_comp_μ_assoc (𝟙_ (KFlat C)) P _).trans
    (derivedTensorLeftUnitor_hom_app_Q C P.obj).symm

/-- The inverse comparison followed by the derived left unitor is the localized left unitor. -/
@[reassoc (attr := simp)]
lemma _root_.DerivedCategory.derivedTensorIso_inv_leftUnitor (X : DerivedCategory C) :
    ((derivedTensorIso C).inv.app (𝟙_ (DerivedCategory C))).app X ≫
      (derivedTensorLeftUnitor C).hom.app X = (λ_ X).hom := by
  rw [← X.derivedTensorIso_leftUnitor, Iso.inv_hom_id_app_app_assoc]

/-- The localized right unit constraint agrees with the derived right unitor. -/
@[reassoc (attr := simp)]
lemma _root_.DerivedCategory.derivedTensorIso_rightUnitor (X : DerivedCategory C) :
    ((derivedTensorIso C).hom.app X).app (𝟙_ (DerivedCategory C)) ≫ (ρ_ X).hom =
      (derivedTensorRightUnitor C).hom.app X := by
  suffices (derivedTensorFlipIso C).hom.app (𝟙_ (DerivedCategory C)) ≫
      (rightUnitorNatIso _).hom = (derivedTensorRightUnitor C).hom by
    simpa only [NatTrans.comp_app, derivedTensorFlipIso_hom_app_app,
      rightUnitorNatIso_hom_app] using NatTrans.congr_app this X
  apply Localization.natTrans_ext L W
  intro P
  rw [NatTrans.comp_app, rightUnitorNatIso_hom_app]
  rw [LaxMonoidal.right_unitality (L), ι_comp_Q_ε C, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Functor.comp_map, Functor.Monoidal.map_rightUnitor]
  simp only [ObjectProperty.ι_δ, ObjectProperty.ι_η, ObjectProperty.ι_obj,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (derivedTensorIso_hom_app_app_comp_μ_assoc P (𝟙_ (KFlat C)) _).trans
    (derivedTensorRightUnitor_hom_app_Q C P.obj).symm

/-- The inverse comparison followed by the derived right unitor is the localized right unitor. -/
@[reassoc (attr := simp)]
lemma _root_.DerivedCategory.derivedTensorIso_inv_rightUnitor (X : DerivedCategory C) :
    ((derivedTensorIso C).inv.app X).app (𝟙_ (DerivedCategory C)) ≫
      (derivedTensorRightUnitor C).hom.app X = (ρ_ X).hom := by
  rw [← X.derivedTensorIso_rightUnitor, Iso.inv_hom_id_app_app_assoc]

/-- Shift comparison for left tensoring in the localized monoidal category. -/
scoped instance _root_.DerivedCategory.tensorLeftCommShift (X : DerivedCategory C) :
    (tensorLeft X).CommShift ℤ :=
  CommShift.ofIso ((derivedTensorIso C).app X) ℤ

/-- The comparison with localized left tensoring commutes with shifts. -/
scoped instance _root_.DerivedCategory.derivedTensorIso_app_commShift (X : DerivedCategory C) :
    NatTrans.CommShift ((derivedTensorIso C).app X).hom ℤ :=
  CommShift.ofIso_compatibility ((derivedTensorIso C).app X) ℤ

/-- Changing the fixed left factor of the localized tensor product respects shifts. -/
scoped instance _root_.Quiver.Hom.curriedTensor_map_commShift
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    NatTrans.CommShift ((curriedTensor (DerivedCategory C)).map f) ℤ := by
  rw [← NatIso.naturality_1 (derivedTensorIso C) f, ← Iso.app_inv, ← Iso.app_hom]
  infer_instance

/-- Left tensoring in the localized monoidal category is exact. -/
scoped instance _root_.DerivedCategory.tensorLeft_isTriangulated (X : DerivedCategory C) :
    (tensorLeft X).IsTriangulated :=
  isTriangulated_of_iso ((derivedTensorIso C).app X)

/-- Shift comparison for right tensoring in the localized monoidal category. -/
scoped instance _root_.DerivedCategory.tensorRightCommShift (X : DerivedCategory C) :
    (tensorRight X).CommShift ℤ :=
  CommShift.ofIso ((derivedTensorFlipIso C).app X) ℤ

/-- The comparison with localized right tensoring commutes with shifts. -/
scoped instance _root_.DerivedCategory.derivedTensorFlipIso_app_commShift (X : DerivedCategory C) :
    NatTrans.CommShift ((derivedTensorFlipIso C).app X).hom ℤ :=
  CommShift.ofIso_compatibility ((derivedTensorFlipIso C).app X) ℤ

/-- Changing the fixed right factor of the localized tensor product respects shifts. -/
scoped instance _root_.Quiver.Hom.curriedTensor_flip_map_commShift
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    NatTrans.CommShift ((curriedTensor (DerivedCategory C)).flip.map f) ℤ := by
  rw [← NatIso.naturality_1 (derivedTensorFlipIso C) f, ← Iso.app_inv, ← Iso.app_hom]
  infer_instance

/-- Right tensoring in the localized monoidal category is exact. -/
scoped instance _root_.DerivedCategory.tensorRight_isTriangulated (X : DerivedCategory C) :
    (tensorRight X).IsTriangulated :=
  isTriangulated_of_iso ((derivedTensorFlipIso C).app X)

/-- Exact tensoring on either side makes the localized monoidal structure preadditive. -/
scoped instance derivedMonoidalPreadditive : MonoidalPreadditive (DerivedCategory C) where
  whiskerLeft_zero {X _ _} := (tensorLeft X).map_zero _ _
  zero_whiskerRight {X _ _} := (tensorRight X).map_zero _ _
  whiskerLeft_add {X _ _} _ _ := (tensorLeft X).map_add
  add_whiskerRight {X _ _} _ _ := (tensorRight X).map_add

/-- The two shifts of the localized tensor product commute up to the Koszul sign. -/
scoped instance curriedTensorCommShift₂Int :
    (curriedTensor (DerivedCategory C)).CommShift₂Int where
  comm X Y m n := by
    let := shiftFunctorCommShift (DerivedCategory C) m
    let G := curriedTensor (DerivedCategory C)
    suffices NatTrans.CommShift (G.commShiftIso₁ X m).hom ℤ from
      (G.commShift_commShiftIso₁_hom_iff X m).mp this Y n
    have h : ((derivedTensorIso C).app (X⟦m⟧)).hom ≫ (G.commShiftIso₁ X m).hom =
        ((derivedTensor C).commShiftIso₁ X m).hom ≫
          whiskerRight ((derivedTensorIso C).app X).hom (shiftFunctor _ m) := by
      ext Z
      simpa [G] using (NatTrans.shift_app_comm ((derivedTensorFlipIso C).app Z).hom m X).symm
    rw [← Iso.eq_inv_comp] at h
    rw [h]
    have := ((derivedTensor C).commShift_commShiftIso₁_hom_iff X m).mpr
      (fun Z a ↦ (derivedTensor C).commShift₂_comm .int X Z m a)
    infer_instance

/-- The comparison with localized tensoring respects both families of shifts. -/
scoped instance derivedTensorIso_commShift₂Int :
    NatTrans.CommShift₂Int (derivedTensorIso C).hom where
  commShift_app X := derivedTensorIso_app_commShift X
  commShift_flipApp X := derivedTensorFlipIso_app_commShift X

/-- The inverse comparison with derived tensoring respects both families of shifts. -/
scoped instance derivedTensorIso_inv_commShift₂Int :
    NatTrans.CommShift₂Int (derivedTensorIso C).inv where
  commShift_app X := NatTrans.CommShift.of_iso_inv ((derivedTensorIso C).app X) ℤ
  commShift_flipApp X := NatTrans.CommShift.of_iso_inv ((derivedTensorFlipIso C).app X) ℤ

end TauCeti
