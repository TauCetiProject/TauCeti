/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Shift
public import TauCeti.CategoryTheory.Shift.CommShift.Localization
public import TauCeti.CategoryTheory.Shift.CommShift.Two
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

Under the braided and graded tensor hypotheses of `TauCeti.derivedTensor` and a K-flat left
derivability structure, the two families are coherent for addition of shifts and give
`Functor.CommShift` structures in each variable. The derived braiding exchanges them.
Interchanging shifts by `m` and `n` contributes the sign `(-1)^(m*n)`, as for the signed
totalization shifts of Joël Riou in `Mathlib.Algebra.Homology.BifunctorShift`.

## Main declarations

* `TauCeti.derivedTensorShift₁Iso`, `TauCeti.derivedTensorShift₂Iso`: the isomorphisms on the
  derived category, computed on complexes by
  `TauCeti.derivedTensorShift₁Iso_hom_app_app_comp_counit` and
  `TauCeti.derivedTensorShift₂Iso_hom_app_app_comp_counit`.
* `TauCeti.derivedTensorShift₁Iso_hom_app_comp_rightUnitor`,
  `TauCeti.derivedTensorShift₂Iso_hom_app_comp_leftUnitor`: compatibility with the unitors.
* `TauCeti.derivedTensorShift₁Iso_zero_hom_app_app`,
  `TauCeti.derivedTensorShift₂Iso_zero_hom_app_app`: the shift by `0`.
* `DerivedCategory.derivedTensorObjCommShift`, `DerivedCategory.derivedTensorFlipObjCommShift`:
  coherent shifts in the second and first variables, respectively.
* `TauCeti.derivedTensorShift₂Iso_hom_app_app_comp_braiding`,
  `TauCeti.derivedTensorShift₁Iso_hom_app_app_comp_braiding`: the braiding exchanges the two
  families.
* `DerivedCategory.derivedTensorBraiding_commShift`,
  `DerivedCategory.derivedTensorBraiding_flipApp_commShift`: the braiding commutes with shifts in
  each variable.
* `TauCeti.derivedTensorCommShift₂Int`: the signed interchange law.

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
private def shift₁Counit (n : ℤ) :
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
private def shift₂Counit (n : ℤ) :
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

private instance isIso_leftDerived₂Lift_shift₁Counit (n : ℤ) :
    IsIso (leftDerived₂Lift _ (shiftCounit (C := C) n)
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ (shift₁Counit n)) :=
  isIso_leftDerived₂Lift n _ _ fun K L _ ↦ by
    dsimp [shift₁Counit]
    infer_instance

private instance isIso_leftDerived₂Lift_shift₂Counit (n : ℤ) :
    IsIso (leftDerived₂Lift _ (shiftCounit (C := C) n)
      (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _ (shift₂Counit n)) :=
  isIso_leftDerived₂Lift n _ _ fun K L _ ↦ by
    dsimp [shift₂Counit]
    infer_instance

variable (C) in
/-- **Shifting the first factor of a derived tensor product.** The isomorphism
`X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in `X` and `Y`. On complexes it is
`CochainComplex.mapBifunctorShift₁Iso`, which involves no signs. -/
def derivedTensorShift₁Iso (n : ℤ) :
    shiftFunctor (DerivedCategory C) n ⋙ derivedTensor C ≅
      derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n) :=
  asIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (shift₁Counit n))

variable (C) in
/-- **Shifting the second factor of a derived tensor product.** The isomorphism
`X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧`, natural in `X` and `Y`. On complexes it is
`CochainComplex.mapBifunctorShift₂Iso`, which involves the sign `(-1) ^ (p * n)` in first degree
`p`. -/
def derivedTensorShift₂Iso (n : ℤ) :
    derivedTensor C ⋙ (whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory C) n) ≅
      derivedTensor C ⋙ (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory C) n) :=
  asIso (leftDerived₂Lift _ (shiftCounit n) (quasiIso C (.up ℤ)) (quasiIso C (.up ℤ)) _
    (shift₂Counit n))

/-- On complexes, the isomorphism `X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧` is computed by
`CochainComplex.mapBifunctorShift₁Iso`. -/
@[reassoc]
theorem derivedTensorShift₁Iso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) (n : ℤ) :
    ((derivedTensorShift₁Iso C n).hom.app (Q.obj K)).app (Q.obj L) ≫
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
theorem derivedTensorShift₂Iso_hom_app_app_comp_counit (K L : CochainComplex C ℤ) (n : ℤ) :
    ((derivedTensorShift₂Iso C n).hom.app (Q.obj K)).app (Q.obj L) ≫
        (((derivedTensorCounit C).app K).app L)⟦n⟧' =
      ((derivedTensor C).obj (Q.obj K)).map ((Q.commShiftIso n).inv.app L) ≫
        ((derivedTensorCounit C).app K).app (L⟦n⟧) ≫
          Q.map (CochainComplex.mapBifunctorShift₂Iso K L
            (MonoidalCategory.curriedTensor C) n).hom ≫ (Q.commShiftIso n).hom.app (K ⊗ L) := by
  rw [← shiftCounit_app_app]
  exact leftDerived₂_fac_app_app _ _ _ _ _ _ _ _

/-- For the shift by `0`, the isomorphism `X⟦0⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦0⟧` is the identity of `X ⊗ᴸ Y`, up
to the identification of the shift by `0` with the identity functor. -/
theorem derivedTensorShift₁Iso_zero_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorShift₁Iso C 0).hom.app X).app Y =
      ((derivedTensor C).map ((shiftFunctorZero (DerivedCategory C) ℤ).hom.app X)).app Y ≫
        (shiftFunctorZero (DerivedCategory C) ℤ).inv.app (((derivedTensor C).obj X).obj Y) := by
  have h : (derivedTensorShift₁Iso C 0).hom =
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
    rw [derivedTensorShift₁Iso_hom_app_app_comp_counit,
      CochainComplex.mapBifunctorShift₁Iso_curriedTensor_zero_hom, Functor.map_comp_assoc,
      ← reassoc_of% h₁, h₂,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Q.commShiftIso_zero_inv_app_comp_map_shiftFunctorZero_hom_app]
  simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, whiskeringRight_map_app_app]
    using congr_app (congr_app h X) Y

/-- For the shift by `0`, the isomorphism `X ⊗ᴸ Y⟦0⟧ ≅ (X ⊗ᴸ Y)⟦0⟧` is the identity of `X ⊗ᴸ Y`, up
to the identification of the shift by `0` with the identity functor. -/
theorem derivedTensorShift₂Iso_zero_hom_app_app (X Y : DerivedCategory C) :
    ((derivedTensorShift₂Iso C 0).hom.app X).app Y =
      ((derivedTensor C).obj X).map ((shiftFunctorZero (DerivedCategory C) ℤ).hom.app Y) ≫
        (shiftFunctorZero (DerivedCategory C) ℤ).inv.app (((derivedTensor C).obj X).obj Y) := by
  have h : (derivedTensorShift₂Iso C 0).hom =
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
    rw [derivedTensorShift₂Iso_hom_app_app_comp_counit,
      CochainComplex.mapBifunctorShift₂Iso_curriedTensor_zero_hom, Functor.map_comp_assoc,
      ← reassoc_of% h₁, h₂,
      ← Functor.map_comp_assoc, Q.commShiftIso_zero_inv_app_comp_map_shiftFunctorZero_hom_app]
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskeringLeft_map_app_app,
    whiskeringRight_map_app_app] using congr_app (congr_app h X) Y

/-- The isomorphism `X⟦n⟧ ⊗ᴸ 𝟙 ≅ (X ⊗ᴸ 𝟙)⟦n⟧` is compatible with the derived right unitor. -/
@[reassoc]
theorem derivedTensorShift₁Iso_hom_app_comp_rightUnitor (X : DerivedCategory C) (n : ℤ) :
    ((derivedTensorShift₁Iso C n).hom.app X).app ((singleFunctor C 0).obj (𝟙_ C)) ≫
        ((derivedTensorRightUnitor C).hom.app X)⟦n⟧' =
      (derivedTensorRightUnitor C).hom.app (X⟦n⟧) :=
  Q.app_comp_shift_map_app_of_isLocalization (quasiIso C (.up ℤ)) (derivedTensorRightUnitor C).hom
    (((flipFunctor _ _ _).map (derivedTensorShift₁Iso C n).hom).app _)
    (fun K ↦ K ⊗ 𝟙_ (CochainComplex C ℤ))
    (fun K ↦ ((derivedTensorCounit C).app K).app (𝟙_ (CochainComplex C ℤ))) (fun K ↦ (ρ_ K).hom)
    (fun K ↦ (CochainComplex.mapBifunctorShift₁Iso K (𝟙_ (CochainComplex C ℤ))
      (MonoidalCategory.curriedTensor C) n).hom)
    (derivedTensorRightUnitor_hom_app_Q C)
    (fun K ↦ derivedTensorShift₁Iso_hom_app_app_comp_counit K (𝟙_ (CochainComplex C ℤ)) n)
    (fun K ↦ CochainComplex.mapBifunctorShift₁Iso_hom_comp_rightUnitor K n) X

/-- The isomorphism `𝟙 ⊗ᴸ Y⟦n⟧ ≅ (𝟙 ⊗ᴸ Y)⟦n⟧` is compatible with the derived left unitor. -/
@[reassoc]
theorem derivedTensorShift₂Iso_hom_app_comp_leftUnitor (Y : DerivedCategory C) (n : ℤ) :
    ((derivedTensorShift₂Iso C n).hom.app ((singleFunctor C 0).obj (𝟙_ C))).app Y ≫
        ((derivedTensorLeftUnitor C).hom.app Y)⟦n⟧' =
      (derivedTensorLeftUnitor C).hom.app (Y⟦n⟧) :=
  Q.app_comp_shift_map_app_of_isLocalization (quasiIso C (.up ℤ)) (derivedTensorLeftUnitor C).hom
    ((derivedTensorShift₂Iso C n).hom.app _)
    (fun L ↦ 𝟙_ (CochainComplex C ℤ) ⊗ L)
    (fun L ↦ ((derivedTensorCounit C).app (𝟙_ (CochainComplex C ℤ))).app L) (fun L ↦ (λ_ L).hom)
    (fun L ↦ (CochainComplex.mapBifunctorShift₂Iso (𝟙_ (CochainComplex C ℤ)) L
      (MonoidalCategory.curriedTensor C) n).hom)
    (derivedTensorLeftUnitor_hom_app_Q C)
    (fun L ↦ derivedTensorShift₂Iso_hom_app_app_comp_counit (𝟙_ (CochainComplex C ℤ)) L n)
    (fun L ↦ CochainComplex.mapBifunctorShift₂Iso_hom_comp_leftUnitor L n) Y

end TauCeti

namespace DerivedCategory

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

open TauCeti
open CochainComplex (kFlatTensor_commShiftIso_hom_app_Q
  derivedTensorBraiding_hom_app_app_comp_counit derivedTensorBraiding_hom_app_app_comp_counit_assoc)

local notation "E" => leftDerivedTensorObjIsoKFlatTensor (derivedTensor D) (derivedTensorCounit D)

-- On a K-flat model the second shift is the signed shift of the localized tensor functor.
private lemma _root_.CochainComplex.derivedTensorShift₂Iso_comp_model
    (P : CochainComplex D ℤ) [P.IsKFlat] (n : ℤ) :
    (derivedTensorShift₂Iso D n).hom.app (Q.obj P) ≫
      whiskerRight (E P).hom (shiftFunctor _ n) =
    whiskerLeft (shiftFunctor _ n) (E P).hom ≫ (P.kFlatTensor.commShiftIso n).hom := by
  refine Localization.natTrans_ext Q (quasiIso D (.up ℤ)) fun L ↦ ?_
  rw [← cancel_mono ((P.kFlatTensorModelIso.hom.app L)⟦n⟧')]
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Category.assoc,
    ← Functor.map_comp, leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp,
    kFlatTensor_commShiftIso_hom_app_Q]
  -- Both the monoidal tensor and the value of map₂CochainComplex are tensorObj P L.
  simpa [← NatTrans.naturality_assoc] using!
    derivedTensorShift₂Iso_hom_app_app_comp_counit P L n

/-- Derived tensoring with a fixed left factor commutes with shifts by the signed
second-variable comparison. -/
instance derivedTensorObjCommShift (X : DerivedCategory D) :
    ((derivedTensor D).obj X).CommShift ℤ where
  commShiftIso n := (derivedTensorShift₂Iso D n).app X
  commShiftIso_zero := by
    ext Y
    rw [Iso.app_hom, CommShift.isoZero_hom_app, derivedTensorShift₂Iso_zero_hom_app_app]
  commShiftIso_add a b := by
    obtain ⟨P, _, ⟨i⟩⟩ := exists_isKFlat_Q_obj_iso X
    refine commShiftIso_add_of_iso _ ((E P).symm ≪≫ (derivedTensor D).mapIso i)
      (fun n ↦ (derivedTensorShift₂Iso D n).app X) ?_ a b
    intro n Y
    have h := congr_app (P.derivedTensorShift₂Iso_comp_model n) Y
    have hi := congr_app ((derivedTensorShift₂Iso D n).hom.naturality i.hom) Y
    dsimp at h hi
    rw [← cancel_epi ((E P).hom.app (Y⟦n⟧))]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, NatTrans.comp_app, Iso.app_hom,
      Category.assoc, Iso.hom_inv_id_app_assoc, ← reassoc_of% h, ← Functor.map_comp]
    simp [hi]

/-- The comparison in the second variable is the component of `derivedTensorShift₂Iso`. -/
lemma commShiftIso_derivedTensor_obj (X : DerivedCategory D) (n : ℤ) :
    ((derivedTensor D).obj X).commShiftIso n = (derivedTensorShift₂Iso D n).app X := (rfl)

/-- The comparison with tensoring by a K-flat complex respects shifts. -/
instance _root_.CochainComplex.leftDerivedTensorObjIsoKFlatTensor_commShift
    (P : CochainComplex D ℤ) [P.IsKFlat] : NatTrans.CommShift (E P).hom ℤ :=
  ⟨fun n ↦ by simpa only [commShiftIso_derivedTensor_obj, Iso.app_hom] using
    P.derivedTensorShift₂Iso_comp_model n⟩

/-- Changing the fixed left factor by any derived morphism respects shifts. -/
instance _root_.Quiver.Hom.derivedTensor_map_commShift
    {X Y : DerivedCategory D} (f : X ⟶ Y) :
    NatTrans.CommShift ((derivedTensor D).map f) ℤ where
  shift_comm n := by
    simpa only [commShiftIso_derivedTensor_obj, Iso.app_hom, Functor.comp_map,
      whiskeringLeft_obj_map, whiskeringRight_obj_map] using
      ((derivedTensorShift₂Iso D n).hom.naturality f).symm

-- Both comparisons of shifts with the braiding reduce to complexes: `s` and `s'` are lifts of the
-- comparisons `m` and `m'` of total complexes, `b` is a component of the braiding and `t` is the
-- braiding of complexes.
private lemma comp_braiding_shift_of_counit {n : ℤ}
    {G G' : DerivedCategory D ⥤ DerivedCategory D ⥤ DerivedCategory D}
    (s : G ⟶ (derivedTensor D).flip ⋙
      (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory D) n))
    (s' : G' ⟶ derivedTensor D ⋙
      (whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory D) n))
    (b : G ⟶ G') {T T' : CochainComplex D ℤ → CochainComplex D ℤ → CochainComplex D ℤ}
    {c : ∀ K L, (G.obj (Q.obj K)).obj (Q.obj L) ⟶ Q.obj (T K L)}
    {c' : ∀ K L, (G'.obj (Q.obj K)).obj (Q.obj L) ⟶ Q.obj (T' K L)}
    {m : ∀ K L, T K L ⟶ (L ⊗ K)⟦n⟧} {m' : ∀ K L, T' K L ⟶ (K ⊗ L)⟦n⟧}
    {t : ∀ K L, T K L ⟶ T' K L}
    (hs : ∀ K L, (s.app (Q.obj K)).app (Q.obj L) ≫ (((derivedTensorCounit D).app L).app K)⟦n⟧' =
      c K L ≫ Q.map (m K L) ≫ (Q.commShiftIso n).hom.app (L ⊗ K))
    (hs' : ∀ K L, (s'.app (Q.obj K)).app (Q.obj L) ≫
        (((derivedTensorCounit D).app K).app L)⟦n⟧' =
      c' K L ≫ Q.map (m' K L) ≫ (Q.commShiftIso n).hom.app (K ⊗ L))
    (hb : ∀ K L, (b.app (Q.obj K)).app (Q.obj L) ≫ c' K L = c K L ≫ Q.map (t K L))
    (hm : ∀ K L, m K L ≫ (β_ L K).hom⟦n⟧' = t K L ≫ m' K L) (X Y : DerivedCategory D) :
    (s.app X).app Y ≫ (((derivedTensorBraiding D).hom.app Y).app X)⟦n⟧' =
      (b.app X).app Y ≫ (s'.app X).app Y := by
  have h : s ≫ whiskerRight ((flipFunctor _ _ _).map (derivedTensorBraiding D).hom)
      ((whiskeringRight _ _ _).obj (shiftFunctor (DerivedCategory D) n)) = b ≫ s' := by
    refine TauCeti.shift_hom_ext fun K L ↦ ?_
    have hQ := (Q.commShiftIso n).hom.naturality (β_ L K).hom
    dsimp at hQ
    simp only [NatTrans.comp_app, flipFunctor_map_app_app, whiskerRight_app,
      whiskeringRight_obj_map, Category.assoc]
    rw [← Functor.map_comp, derivedTensorBraiding_hom_app_app_comp_counit, Functor.map_comp,
      reassoc_of% hs K L, ← hQ, ← Functor.map_comp_assoc, hm, hs', reassoc_of% hb K L,
      Functor.map_comp_assoc]
  simpa only [NatTrans.comp_app, flipFunctor_map_app_app, whiskerRight_app,
    whiskeringRight_obj_map] using congr_app (congr_app h X) Y

/-- **Shifts and the braiding.** The braiding exchanges the isomorphisms `X ⊗ᴸ Y⟦n⟧ ≅ (X ⊗ᴸ Y)⟦n⟧`
and `Y⟦n⟧ ⊗ᴸ X ≅ (Y ⊗ᴸ X)⟦n⟧`. -/
@[reassoc]
theorem _root_.TauCeti.derivedTensorShift₂Iso_hom_app_app_comp_braiding (X Y : DerivedCategory D)
    (n : ℤ) :
    ((derivedTensorShift₂Iso D n).hom.app X).app Y ≫
        (((derivedTensorBraiding D).hom.app X).app Y)⟦n⟧' =
      ((derivedTensorBraiding D).hom.app X).app (Y⟦n⟧) ≫
        ((derivedTensorShift₁Iso D n).hom.app Y).app X := by
  refine comp_braiding_shift_of_counit
    ((flipFunctor _ _ _).map (derivedTensorShift₂Iso D n).hom) (derivedTensorShift₁Iso D n).hom
    (whiskerLeft (shiftFunctor _ n) ((flipFunctor _ _ _).map (derivedTensorBraiding D).hom))
    (t := fun K L ↦ (β_ L (K⟦n⟧)).hom)
    (fun K L ↦ (derivedTensorShift₂Iso_hom_app_app_comp_counit L K n).trans
      (Category.assoc _ _ _).symm)
    (fun K L ↦ (derivedTensorShift₁Iso_hom_app_app_comp_counit K L n).trans
      (Category.assoc _ _ _).symm)
    (fun K L ↦ ?_)
    (fun K L ↦ CochainComplex.mapBifunctorShift₂Iso_hom_comp_tensorBraiding_hom_shift L K n) Y X
  have hb := ((derivedTensorBraiding D).hom.app (Q.obj L)).naturality
    ((Q.commShiftIso n).inv.app K)
  dsimp at hb ⊢
  rw [← reassoc_of% hb, derivedTensorBraiding_hom_app_app_comp_counit, Category.assoc]

/-- **Shifts and the braiding.** The braiding exchanges the isomorphisms `X⟦n⟧ ⊗ᴸ Y ≅ (X ⊗ᴸ Y)⟦n⟧`
and `Y ⊗ᴸ X⟦n⟧ ≅ (Y ⊗ᴸ X)⟦n⟧`. -/
@[reassoc]
theorem _root_.TauCeti.derivedTensorShift₁Iso_hom_app_app_comp_braiding (X Y : DerivedCategory D)
    (n : ℤ) :
    ((derivedTensorShift₁Iso D n).hom.app X).app Y ≫
        (((derivedTensorBraiding D).hom.app X).app Y)⟦n⟧' =
      ((derivedTensorBraiding D).hom.app (X⟦n⟧)).app Y ≫
        ((derivedTensorShift₂Iso D n).hom.app Y).app X := by
  refine comp_braiding_shift_of_counit
    ((flipFunctor _ _ _).map (derivedTensorShift₁Iso D n).hom) (derivedTensorShift₂Iso D n).hom
    (whiskerRight ((flipFunctor _ _ _).map (derivedTensorBraiding D).hom)
      ((whiskeringLeft _ _ _).obj (shiftFunctor _ n)))
    (t := fun K L ↦ (β_ (L⟦n⟧) K).hom)
    (fun K L ↦ (derivedTensorShift₁Iso_hom_app_app_comp_counit L K n).trans
      (Category.assoc _ _ _).symm)
    (fun K L ↦ (derivedTensorShift₂Iso_hom_app_app_comp_counit K L n).trans
      (Category.assoc _ _ _).symm)
    (fun K L ↦ ?_)
    (fun K L ↦ CochainComplex.mapBifunctorShift₁Iso_hom_comp_tensorBraiding_hom_shift L K n) Y X
  have hb := NatTrans.naturality_app (derivedTensorBraiding D).hom (Q.obj K)
    ((Q.commShiftIso n).inv.app L)
  dsimp at hb ⊢
  rw [← reassoc_of% hb, derivedTensorBraiding_hom_app_app_comp_counit, Category.assoc]

/-- Derived tensoring with a fixed right factor commutes with shifts by the
first-variable comparison. -/
instance derivedTensorFlipObjCommShift (X : DerivedCategory D) :
    ((derivedTensor D).flip.obj X).CommShift ℤ where
  commShiftIso n := ((flipFunctor _ _ _).mapIso (derivedTensorShift₁Iso D n)).app X
  commShiftIso_zero := by
    ext Y
    simp only [CommShift.isoZero_hom_app, flip_obj_map, Iso.app_hom, Functor.mapIso_hom,
      flipFunctor_map_app_app, derivedTensorShift₁Iso_zero_hom_app_app, flip_obj_obj]
  commShiftIso_add a b := by
    exact commShiftIso_add_of_iso _ ((derivedTensorBraiding D).app X)
      (fun n ↦ ((flipFunctor _ _ _).mapIso (derivedTensorShift₁Iso D n)).app X)
      (fun n Y ↦ derivedTensorShift₂Iso_hom_app_app_comp_braiding X Y n) a b

/-- The comparison in the first variable is the flipped component of `derivedTensorShift₁Iso`. -/
lemma commShiftIso_derivedTensor_flip_obj (X : DerivedCategory D) (n : ℤ) :
    ((derivedTensor D).flip.obj X).commShiftIso n =
      ((flipFunctor _ _ _).mapIso (derivedTensorShift₁Iso D n)).app X := (rfl)

/-- The derived braiding exchanges the two shift comparisons. -/
instance derivedTensorBraiding_commShift (X : DerivedCategory D) :
    NatTrans.CommShift ((derivedTensorBraiding D).app X).hom ℤ where
  shift_comm n := by
    ext Y
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Iso.app_hom,
      commShiftIso_derivedTensor_obj, commShiftIso_derivedTensor_flip_obj, Functor.mapIso_hom,
      flipFunctor_map_app_app] using derivedTensorShift₂Iso_hom_app_app_comp_braiding X Y n

/-- The derived braiding with a fixed right factor exchanges the two shift comparisons. Its target,
by definition `(derivedTensor D).flip.flip.obj Y`, is written `(derivedTensor D).obj Y`, which has
the comparison of shifts in the second variable. -/
instance derivedTensorBraiding_flipApp_commShift (Y : DerivedCategory D) :
    NatTrans.CommShift (F₁ := (derivedTensor D).flip.obj Y) (F₂ := (derivedTensor D).obj Y)
      ((derivedTensorBraiding D).hom.flipApp Y) ℤ where
  shift_comm n := by
    ext X
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Iso.app_hom,
      commShiftIso_derivedTensor_obj, commShiftIso_derivedTensor_flip_obj, Functor.mapIso_hom,
      flipFunctor_map_app_app] using
      derivedTensorShift₁Iso_hom_app_app_comp_braiding X Y n

/-- Changing the fixed right factor by any derived morphism respects shifts. -/
instance _root_.Quiver.Hom.derivedTensor_flip_map_commShift
    {X Y : DerivedCategory D} (f : X ⟶ Y) :
    NatTrans.CommShift ((derivedTensor D).flip.map f) ℤ where
  shift_comm n := by
    ext Z
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Iso.app_hom,
      commShiftIso_derivedTensor_flip_obj, Functor.mapIso_hom, flipFunctor_map_app_app,
      flip_map_app, Functor.comp_map, Functor.comp_obj, whiskeringRight_obj_obj] using
      (((derivedTensorShift₁Iso D n).hom.app Z).naturality f).symm

local notation "F" => derivedTensor D

/-- On a K-flat first factor the first-variable shift agrees with shifting the
model of the localized tensor functor. -/
lemma _root_.CochainComplex.derivedTensor_map_comp_commShiftIso₁_hom
    (P : CochainComplex D ℤ) [P.IsKFlat] (m : ℤ) :
    (F).map ((Q.commShiftIso m).hom.app P) ≫ ((F).commShiftIso₁ (Q.obj P) m).hom =
      (E (P⟦m⟧)).hom ≫ (P.kFlatTensorShiftIso m).hom ≫
        whiskerRight (E P).inv (shiftFunctor _ m) := by
  refine Localization.natTrans_ext Q (quasiIso D (.up ℤ)) fun L ↦ ?_
  rw [← cancel_mono ((((derivedTensorCounit D).app P).app L)⟦m⟧')]
  simp only [NatTrans.comp_app, commShiftIso₁_hom_app, Category.assoc, whiskerRight_app,
    commShiftIso_derivedTensor_flip_obj, Iso.app_hom, Functor.mapIso_hom, flipFunctor_map_app_app]
  have h := ((F).map ((Q.commShiftIso m).hom.app P)).app (Q.obj L) ≫=
    derivedTensorShift₁Iso_hom_app_app_comp_counit P L m
  rw [← Iso.app_hom, ← Iso.app_inv, Iso.map_hom_inv_id_app_assoc, Iso.app_hom] at h
  rw [← leftDerivedTensorObjIsoKFlatTensor_hom_app_Q_comp F (derivedTensorCounit D) P L,
    ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  -- The monoidal tensor of cochain complexes is HomologicalComplex.tensorObj.
  simpa [CochainComplex.kFlatTensorShiftIso_hom_app_Q, ← Functor.map_comp] using! h

/-- The two shift comparisons of the derived tensor product commute up to `(-1)^(m*n)`. -/
instance _root_.TauCeti.derivedTensorCommShift₂Int : (F).CommShift₂Int where
  comm X Y m n := by
    let := shiftFunctorCommShift (DerivedCategory D) m
    suffices NatTrans.CommShift ((F).commShiftIso₁ X m).hom ℤ from
      ((F).commShift_commShiftIso₁_hom_iff X m).mp this Y n
    obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_Q_obj_iso X
    have h := (F).commShiftIso₁_hom_naturality e.hom m
    have h' := (F).map ((Q.commShiftIso m).hom.app P) ≫= h
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc,
      CochainComplex.derivedTensor_map_comp_commShiftIso₁_hom, ← IsIso.eq_inv_comp] at h'
    rw [h']
    have := P.kFlatTensorShiftIso_commShift m
    have := NatTrans.CommShift.of_isIso
      ((F).map ((Q.commShiftIso m).hom.app P ≫ e.hom⟦m⟧')) ℤ
    infer_instance

end DerivedCategory
