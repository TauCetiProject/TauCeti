/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Shift
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Shift
public import TauCeti.CategoryTheory.Shift.CommShift.Zero

/-!
# Shifts and derived tensor products

Let `C` be an abelian monoidal category with a derived tensor product `⊗ᴸ` on its unbounded derived
category. This file constructs, for every integer `n`, the isomorphisms
`X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` and `X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in both variables.

They are derived from the isomorphisms `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` and `K ⊗ L⟦n⟧ ≅ (K ⊗ L)⟦n⟧` of total
tensor products of cochain complexes, which are Mathlib's `CochainComplex.mapBifunctorShift₁Iso`
and `CochainComplex.mapBifunctorShift₂Iso` for the tensor product bifunctor. The first is the
identity on the summands `K.X p ⊗ L.X q`, and the second is multiplication by `(-1) ^ (p * n)` in
first degree `p`; their compatibilities with the unitors on complexes are in
`TauCeti/Algebra/Homology/Monoidal/Tensor/Shift.lean`.

The file also proves that these isomorphisms are compatible with the unit of `⊗ᴸ` on the side which
is not shifted, and that both are the identity for `n = 0`. These are the properties used for
the unit laws of cup products.

## Main declarations

* `TauCeti.derivedTensorShiftLeftIso`, `TauCeti.derivedTensorShiftRightIso`: the isomorphisms on the
  derived category, computed on complexes by
  `TauCeti.derivedTensorShiftLeftIso_hom_app_app_comp_counit` and
  `TauCeti.derivedTensorShiftRightIso_hom_app_app_comp_counit`.
* `TauCeti.derivedTensorShiftLeftIso_hom_app_comp_rightUnitor`,
  `TauCeti.derivedTensorShiftRightIso_hom_app_comp_leftUnitor`: compatibility with the unitors.
* `TauCeti.derivedTensorShiftLeftIso_zero_hom_app_app`,
  `TauCeti.derivedTensorShiftRightIso_zero_hom_app_app`: the shift by `0`.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace TauCeti

open DerivedCategory

section Counits

/-- The counit exhibiting `(K, L) ↦ (K ⊗ᴸ L)⟦n⟧` as a left derived bifunctor. -/
private def shiftCounit (n : ℤ) :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj
      (derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n)) ⟶
        MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n) :=
  whiskerRight (derivedTensorCounit C) ((whiskeringRight _ _ _).obj (shiftFunctor _ n))

private lemma shiftCounit_app_app (n : ℤ) (K L : CochainComplex C ℤ) :
    ((shiftCounit n).app K).app L = (((derivedTensorCounit C).app K).app L)⟦n⟧' := by
  simp [shiftCounit]

private instance isLeftDerivedFunctor₂_shiftCounit (n : ℤ) :
    (derivedTensor C ⋙ (whiskeringRight _ _ _).obj
      (shiftFunctor (DerivedCategory C) n)).IsLeftDerivedFunctor₂ (shiftCounit n)
        (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) :=
  isLeftDerivedFunctor₂_comp_of_isLeftDerivedFunctor₂_tensor Q
    (Localization.inverts _ _) (derivedTensorCounit C) (shiftFunctor _ n)

/-- The counit `K⟦n⟧ ⊗ᴸ L ⟶ (K ⊗ L)⟦n⟧` on complexes. -/
private def shiftLeftCounit (n : ℤ) :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj
      (shiftFunctor (DerivedCategory C) n ⋙ derivedTensor C) ⟶
        MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n) where
  app K :=
    { app L := ((derivedTensor C).map ((Q.commShiftIso n).inv.app K)).app (Q.obj L) ≫
        ((derivedTensorCounit C).app (K⟦n⟧)).app L ≫
          Q.map (CochainComplex.mapBifunctorShift₁Iso K L
            (MonoidalCategory.curriedTensor C) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L)
      naturality L L' g := by
        have h₁ := (Q.commShiftIso n).hom.naturality (K ◁ g)
        have h₂ := derivedTensorCounit_naturality (𝟙 (K⟦n⟧)) g
        have h₃ := NatTrans.shift_app_comm
          ((MonoidalCategory.curriedTensor C).map₂CochainComplex.flip.map g) n K
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
          MonoidalCategory.id_tensorHom] at h₂
        dsimp at h₁ h₃ ⊢
        simp only [Functor.commShiftIso_map₂CochainComplex_flip_hom_app,
          ← whiskerLeft_eq_mapBifunctorMap] at h₃
        rw [NatTrans.naturality_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, ← h₃,
          Functor.map_comp_assoc, h₁]
        simp only [Category.assoc] }
  naturality K K' f := by
    ext L
    have h₀ := (Q.commShiftIso n).inv.naturality f
    have h₁ := (Q.commShiftIso n).hom.naturality (f ▷ L)
    have h₂ := derivedTensorCounit_naturality (f⟦n⟧') (𝟙 L)
    have h₃ := CochainComplex.mapBifunctorShift₁Iso_hom_naturality₁ (f₁ := f)
      (K₂ := L) (F := MonoidalCategory.curriedTensor C) (x := n)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalCategory.tensorHom_id] at h₂
    simp only [← whiskerRight_eq_mapBifunctorMap] at h₃
    dsimp at h₀ h₁ ⊢
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, h₀, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, h₃,
      Functor.map_comp_assoc, h₁]
    simp only [Category.assoc]

/-- The counit `K ⊗ᴸ L⟦n⟧ ⟶ (K ⊗ L)⟦n⟧` on complexes. -/
private def shiftRightCounit (n : ℤ) :
    (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj
      (derivedTensor C ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory C) n)) ⟶
        MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
          (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n) where
  app K :=
    { app L := ((derivedTensor C).obj (Q.obj K)).map ((Q.commShiftIso n).inv.app L) ≫
        ((derivedTensorCounit C).app K).app (L⟦n⟧) ≫
          Q.map (CochainComplex.mapBifunctorShift₂Iso K L
            (MonoidalCategory.curriedTensor C) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L)
      naturality L L' g := by
        have h₀ := (Q.commShiftIso n).inv.naturality g
        have h₁ := (Q.commShiftIso n).hom.naturality (K ◁ g)
        have h₂ := derivedTensorCounit_naturality (𝟙 K) (g⟦n⟧')
        have h₃ := CochainComplex.mapBifunctorShift₂Iso_hom_naturality₂ (K₁ := K)
          (f₂ := g) (F := MonoidalCategory.curriedTensor C) (y := n)
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
          MonoidalCategory.id_tensorHom] at h₂
        simp only [← whiskerLeft_eq_mapBifunctorMap] at h₃
        dsimp at h₀ h₁ ⊢
        rw [← Functor.map_comp_assoc, h₀, Functor.map_comp_assoc, reassoc_of% h₂,
          ← Functor.map_comp_assoc, h₃, Functor.map_comp_assoc, h₁]
        simp only [Category.assoc] }
  naturality K K' f := by
    ext L
    have h₁ := (Q.commShiftIso n).hom.naturality (f ▷ L)
    have h₂ := derivedTensorCounit_naturality f (𝟙 (L⟦n⟧))
    have h₃ := NatTrans.shift_app_comm
      ((MonoidalCategory.curriedTensor C).map₂CochainComplex.map f) n L
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalCategory.tensorHom_id] at h₂
    dsimp at h₁ h₃ ⊢
    simp only [Functor.commShiftIso_map₂CochainComplex_hom_app,
      ← whiskerRight_eq_mapBifunctorMap] at h₃
    rw [← NatTrans.naturality_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, ← h₃,
      Functor.map_comp_assoc, h₁]
    simp only [Category.assoc]

end Counits

/-- A transformation into `(X, Y) ↦ (X ⊗ᴸ Y)⟦n⟧` obtained from a counit that is invertible on
K-flat first factors is an isomorphism. -/
private lemma isIso_leftDerived₂Lift (n : ℤ)
    (G : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C)
    (β : (((whiskeringLeft₂ (DerivedCategory C)).obj Q).obj Q).obj G ⟶
      MonoidalCategory.curriedTensor (CochainComplex C ℤ) ⋙
        (whiskeringRight _ _ _).obj (Q ⋙ shiftFunctor (DerivedCategory C) n))
    (hβ : ∀ (K L : CochainComplex C ℤ) [K.IsKFlat], IsIso ((β.app K).app L)) :
    IsIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) G β) := by
  let Φ := CochainComplex.KFlat.localizerMorphism C
  rw [Φ.isIso_iff_of_hasLeftResolutions Q]
  intro K
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  rw [Φ.isIso_iff_of_hasLeftResolutions Q]
  intro L
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  have h := leftDerived₂_fac_app_app _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ))
    G β K.obj L.obj
  rw [shiftCounit_app_app] at h
  have := hβ K.obj L.obj
  have : IsIso ((((derivedTensorCounit C).app K.obj).app L.obj)⟦n⟧') := inferInstance
  rw [← isIso_comp_right_iff _ ((((derivedTensorCounit C).app K.obj).app L.obj)⟦n⟧'), h]
  infer_instance

/-- Transformations into `(X, Y) ↦ (X ⊗ᴸ Y)⟦n⟧` are determined by their values on complexes. -/
private lemma shift_hom_ext {n : ℤ}
    {G : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C}
    {τ₁ τ₂ : G ⟶ derivedTensor C ⋙
      (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n)}
    (h : ∀ K L : CochainComplex C ℤ,
      (τ₁.app (Q.obj K)).app (Q.obj L) ≫ (((derivedTensorCounit C).app K).app L)⟦n⟧' =
        (τ₂.app (Q.obj K)).app (Q.obj L) ≫ (((derivedTensorCounit C).app K).app L)⟦n⟧') :
    τ₁ = τ₂ := by
  refine leftDerived₂_ext (LF := derivedTensor C ⋙ (whiskeringRight _ _ _).obj
    (shiftFunctor (DerivedCategory C) n)) (L₁ := Q) (L₂ := Q) (α := shiftCounit n)
    (W₁ := quasiIso C (.up ℤ)) (W₂ := quasiIso C (.up ℤ)) ?_
  ext K L
  simpa only [NatTrans.comp_app, whiskeringLeft₂_obj_obj_map_app_app, shiftCounit_app_app]
    using h K L

private instance isIso_leftDerived₂Lift_shiftLeftCounit (n : ℤ) :
    IsIso (leftDerived₂Lift _ (shiftCounit (C := C) n)
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ (shiftLeftCounit n)) :=
  isIso_leftDerived₂Lift n _ _ fun K L _ ↦ by
    dsimp [shiftLeftCounit]
    infer_instance

private instance isIso_leftDerived₂Lift_shiftRightCounit (n : ℤ) :
    IsIso (leftDerived₂Lift _ (shiftCounit (C := C) n)
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ (shiftRightCounit n)) :=
  isIso_leftDerived₂Lift n _ _ fun K L _ ↦ by
    dsimp [shiftRightCounit]
    infer_instance

variable (C) in
/-- **Shifting the first factor of a derived tensor product.** The isomorphism
`X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in `X` and `Y`. On complexes it is
`CochainComplex.mapBifunctorShift₁Iso`, which involves no signs. -/
def derivedTensorShiftLeftIso (n : ℤ) :
    shiftFunctor (DerivedCategory C) n ⋙ derivedTensor C ≅
      derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n) :=
  asIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (shiftLeftCounit n))

variable (C) in
/-- **Shifting the second factor of a derived tensor product.** The isomorphism
`X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in `X` and `Y`. On complexes it is
`CochainComplex.mapBifunctorShift₂Iso`, which involves the sign `(-1) ^ (p * n)` in first degree
`p`. -/
def derivedTensorShiftRightIso (n : ℤ) :
    derivedTensor C ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory C) n) ≅
      derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n) :=
  asIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (shiftRightCounit n))

/-- On complexes, the isomorphism `X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` is computed by
`CochainComplex.mapBifunctorShift₁Iso`. -/
@[reassoc]
theorem derivedTensorShiftLeftIso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) (n : ℤ) :
    ((derivedTensorShiftLeftIso C n).hom.app (Q.obj K)).app (Q.obj L) ≫
        (((derivedTensorCounit C).app K).app L)⟦n⟧' =
      ((derivedTensor C).map ((Q.commShiftIso n).inv.app K)).app (Q.obj L) ≫
        ((derivedTensorCounit C).app (K⟦n⟧)).app L ≫
          Q.map (CochainComplex.mapBifunctorShift₁Iso K L
            (MonoidalCategory.curriedTensor C) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L) := by
  rw [← shiftCounit_app_app]
  exact leftDerived₂_fac_app_app _ _ _ _ _ _ _ _

/-- On complexes, the isomorphism `X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧` is computed by
`CochainComplex.mapBifunctorShift₂Iso`. -/
@[reassoc]
theorem derivedTensorShiftRightIso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) (n : ℤ) :
    ((derivedTensorShiftRightIso C n).hom.app (Q.obj K)).app (Q.obj L) ≫
        (((derivedTensorCounit C).app K).app L)⟦n⟧' =
      ((derivedTensor C).obj (Q.obj K)).map ((Q.commShiftIso n).inv.app L) ≫
        ((derivedTensorCounit C).app K).app (L⟦n⟧) ≫
          Q.map (CochainComplex.mapBifunctorShift₂Iso K L
            (MonoidalCategory.curriedTensor C) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L) := by
  rw [← shiftCounit_app_app]
  exact leftDerived₂_fac_app_app _ _ _ _ _ _ _ _

/-- For the shift by `0`, the isomorphism `X⟦0⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦0⟧` is the identity of `X ⊗ᴸ Y`, up
to the identification of the shift by `0` with the identity functor. -/
theorem derivedTensorShiftLeftIso_zero_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorShiftLeftIso C 0).hom.app X).app Y =
      ((derivedTensor C).map ((shiftFunctorZero (DerivedCategory C) ℤ).hom.app X)).app Y ≫
        (shiftFunctorZero (DerivedCategory C) ℤ).inv.app (((derivedTensor C).obj X).obj Y) := by
  have h : (derivedTensorShiftLeftIso C 0).hom =
      whiskerRight (shiftFunctorZero (DerivedCategory C) ℤ).hom (derivedTensor C) ≫
        whiskerLeft (derivedTensor C)
          ((whiskeringRight _ _ _).map (shiftFunctorZero (DerivedCategory C) ℤ).inv) := by
    refine shift_hom_ext fun K L ↦ ?_
    have h₁ := derivedTensorCounit_naturality
      ((shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app K) (𝟙 L)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalCategory.tensorHom_id, Functor.id_obj] at h₁
    have h₂ := Q.comp_map_shiftFunctorZero_inv_app_comp_commShiftIso_zero_hom_app (A := ℤ)
      (X := K ⊗ L) (((derivedTensorCounit C).app K).app L)
    dsimp at h₂
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, whiskeringRight_map_app_app,
      Category.assoc]
    rw [derivedTensorShiftLeftIso_hom_app_app_comp_counit,
      CochainComplex.mapBifunctorShift₁Iso_curriedTensor_zero_hom, Functor.map_comp_assoc,
      ← reassoc_of% h₁, h₂,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Q.commShiftIso_zero_inv_app_comp_map_shiftFunctorZero_hom_app]
  simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, whiskeringRight_map_app_app]
    using congr_app (congr_app h X) Y

/-- For the shift by `0`, the isomorphism `X ⊗ᴸ Y⟦0⟧ ≅ (X ⊗ᴸ Y)⟦0⟧` is the identity of `X ⊗ᴸ Y`, up
to the identification of the shift by `0` with the identity functor. -/
theorem derivedTensorShiftRightIso_zero_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorShiftRightIso C 0).hom.app X).app Y =
      ((derivedTensor C).obj X).map ((shiftFunctorZero (DerivedCategory C) ℤ).hom.app Y) ≫
        (shiftFunctorZero (DerivedCategory C) ℤ).inv.app (((derivedTensor C).obj X).obj Y) := by
  have h : (derivedTensorShiftRightIso C 0).hom =
      whiskerLeft (derivedTensor C)
          ((whiskeringLeft _ _ _).map (shiftFunctorZero (DerivedCategory C) ℤ).hom) ≫
        whiskerLeft (derivedTensor C)
          ((whiskeringRight _ _ _).map (shiftFunctorZero (DerivedCategory C) ℤ).inv) := by
    refine shift_hom_ext fun K L ↦ ?_
    have h₁ := derivedTensorCounit_naturality (𝟙 K)
      ((shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app L)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalCategory.id_tensorHom, Functor.id_obj] at h₁
    have h₂ := Q.comp_map_shiftFunctorZero_inv_app_comp_commShiftIso_zero_hom_app (A := ℤ)
      (X := K ⊗ L) (((derivedTensorCounit C).app K).app L)
    dsimp at h₂
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskeringLeft_map_app_app,
      whiskeringRight_map_app_app, Category.assoc]
    rw [derivedTensorShiftRightIso_hom_app_app_comp_counit,
      CochainComplex.mapBifunctorShift₂Iso_curriedTensor_zero_hom, Functor.map_comp_assoc,
      ← reassoc_of% h₁, h₂,
      ← Functor.map_comp_assoc, Q.commShiftIso_zero_inv_app_comp_map_shiftFunctorZero_hom_app]
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskeringLeft_map_app_app,
    whiskeringRight_map_app_app] using congr_app (congr_app h X) Y

/-- The isomorphism `X⟦n⟧ ⊗ᴸ 𝟙 ≅ (X ⊗ᴸ 𝟙)⟦n⟧` is compatible with the derived right unitor. -/
@[reassoc]
theorem derivedTensorShiftLeftIso_hom_app_comp_rightUnitor (X : DerivedCategory C) (n : ℤ) :
    ((derivedTensorShiftLeftIso C n).hom.app X).app ((singleFunctor C 0).obj (𝟙_ C)) ≫
        ((derivedTensorRightUnitor C).hom.app X)⟦n⟧' =
      (derivedTensorRightUnitor C).hom.app (X⟦n⟧) :=
  app_comp_shift_map_app_of_Q (derivedTensorRightUnitor C).hom
    (((flipFunctor _ _ _).map (derivedTensorShiftLeftIso C n).hom).app _)
    (fun K ↦ K ⊗ 𝟙_ (CochainComplex C ℤ))
    (fun K ↦ ((derivedTensorCounit C).app K).app (𝟙_ (CochainComplex C ℤ))) (fun K ↦ (ρ_ K).hom)
    (fun K ↦ (CochainComplex.mapBifunctorShift₁Iso K (𝟙_ (CochainComplex C ℤ))
      (MonoidalCategory.curriedTensor C) n).hom)
    (derivedTensorRightUnitor_hom_app_Q C)
    (fun K ↦ derivedTensorShiftLeftIso_hom_app_app_comp_counit K (𝟙_ (CochainComplex C ℤ)) n)
    (fun K ↦ CochainComplex.mapBifunctorShift₁Iso_hom_comp_rightUnitor K n) X

/-- The isomorphism `𝟙 ⊗ᴸ Y⟦n⟧ ≅ (𝟙 ⊗ᴸ Y)⟦n⟧` is compatible with the derived left unitor. -/
@[reassoc]
theorem derivedTensorShiftRightIso_hom_app_comp_leftUnitor (Y : DerivedCategory C) (n : ℤ) :
    ((derivedTensorShiftRightIso C n).hom.app ((singleFunctor C 0).obj (𝟙_ C))).app Y ≫
        ((derivedTensorLeftUnitor C).hom.app Y)⟦n⟧' =
      (derivedTensorLeftUnitor C).hom.app (Y⟦n⟧) :=
  app_comp_shift_map_app_of_Q (derivedTensorLeftUnitor C).hom
    ((derivedTensorShiftRightIso C n).hom.app _)
    (fun L ↦ 𝟙_ (CochainComplex C ℤ) ⊗ L)
    (fun L ↦ ((derivedTensorCounit C).app (𝟙_ (CochainComplex C ℤ))).app L) (fun L ↦ (λ_ L).hom)
    (fun L ↦ (CochainComplex.mapBifunctorShift₂Iso (𝟙_ (CochainComplex C ℤ)) L
      (MonoidalCategory.curriedTensor C) n).hom)
    (derivedTensorLeftUnitor_hom_app_Q C)
    (fun L ↦ derivedTensorShiftRightIso_hom_app_app_comp_counit (𝟙_ (CochainComplex C ℤ)) L n)
    (fun L ↦ CochainComplex.mapBifunctorShift₂Iso_hom_comp_leftUnitor L n) Y

end TauCeti
