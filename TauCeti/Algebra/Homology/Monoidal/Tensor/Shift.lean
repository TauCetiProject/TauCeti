/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map

/-!
# Shifts and tensor products of cochain complexes

For a bifunctor `F`, Mathlib's `CochainComplex.mapBifunctorShift₁Iso` and
`CochainComplex.mapBifunctorShift₂Iso` identify the total complexes of `F(K⟦n⟧, L)` and
`F(K, L⟦n⟧)` with the shift by `n` of the total complex of `F(K, L)`. The first is the identity on
each summand `F(K.X p, L.X q)`, and the second is multiplication by `(-1) ^ (p * n)` there. Mathlib
proves that they are natural in the shifted variable. This file proves that they are natural in
both variables, that the first is the identity for `n = 0`, and, for the tensor product of cochain
complexes, that they are compatible with the unitors on the side which is not shifted and that the
first commutes with the comparison `F K ⊗ F L ≅ F (K ⊗ L)` of an additive monoidal functor `F`.

## Main declarations

* `CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add`: the first isomorphism is the identity on each
  summand.
* `CochainComplex.mapBifunctorShift₁Iso_hom_naturality`,
  `CochainComplex.mapBifunctorShift₂Iso_hom_naturality`: naturality in both variables.
* `CochainComplex.mapBifunctorShift₁Iso_zero_hom`: the first isomorphism for the shift by `0`.
* `CochainComplex.mapBifunctorShift₁Iso_hom_comp_rightUnitor`,
  `CochainComplex.mapBifunctorShift₂Iso_hom_comp_leftUnitor`: compatibility with the unitors.
* `CategoryTheory.Functor.mapBifunctorShift₁Iso_hom_comp_mapCochainTensorIso`: compatibility with
  the tensor comparison of an additive monoidal functor.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

namespace CochainComplex

section Shift₁

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁ : C₁, (F.obj X₁).PreservesZeroMorphisms] (n : ℤ)
  [HasMapBifunctor K L F]

/-- On the summand `F(K.X (p + n), L.X q)`, the isomorphism `F(K⟦n⟧, L) ≅ F(K, L)⟦n⟧` is the
inclusion. -/
@[reassoc]
lemma ι_mapBifunctorShift₁Iso_hom_f_add (p q i : ℤ) (h : p + q = i) :
    ιMapBifunctor (K⟦n⟧) L F p q i h ≫ (mapBifunctorShift₁Iso K L F n).hom.f i =
      ιMapBifunctor K L F (p + n) q (i + n) (by lia) := by
  simp [ι_mapBifunctorShift₁Iso_hom_f K L F n p q i h (p + n) (i + n) rfl rfl]

variable {K L} in
/-- The isomorphism `F(K⟦n⟧, L) ≅ F(K, L)⟦n⟧` is natural in both complexes. -/
@[reassoc]
lemma mapBifunctorShift₁Iso_hom_naturality {K' : CochainComplex C₁ ℤ} {L' : CochainComplex C₂ ℤ}
    [HasMapBifunctor K' L' F] (f : K ⟶ K') (g : L ⟶ L') :
    mapBifunctorMap (f⟦n⟧') g F (.up ℤ) ≫ (mapBifunctorShift₁Iso K' L' F n).hom =
      (mapBifunctorShift₁Iso K L F n).hom ≫ (mapBifunctorMap f g F (.up ℤ))⟦n⟧' := by
  ext i p q h
  simp [ι_mapBifunctorShift₁Iso_hom_f _ _ _ _ _ _ _ _ (p + n) (i + n) rfl rfl,
    ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ _ _ _ _ _ _ (p + n) (i + n) rfl rfl]

/-- For the shift by `0`, the isomorphism `F(K⟦0⟧, L) ≅ F(K, L)⟦0⟧` is the identity of `F(K, L)`,
up to the identifications of `K⟦0⟧` with `K` and of `F(K, L)⟦0⟧` with `F(K, L)`. -/
lemma mapBifunctorShift₁Iso_zero_hom :
    (mapBifunctorShift₁Iso K L F 0).hom =
      mapBifunctorMap (L₁ := K) ((shiftFunctorZero (CochainComplex C₁ ℤ) ℤ).hom.app K) (𝟙 L) F
          (.up ℤ) ≫
        (shiftFunctorZero (CochainComplex D ℤ) ℤ).inv.app (mapBifunctor K L F) := by
  ext i p q h
  rw [ι_mapBifunctorShift₁Iso_hom_f K L F 0 p q i h p i (add_zero p).symm (add_zero i).symm,
    comp_f, ι_mapBifunctorMap_assoc]
  simp [shiftFunctorZero_hom_app_f, shiftFunctorZero_inv_app_f, shiftFunctorObjXIso, XIsoOfEq]

end Shift₁

section Shift₂

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁ : C₁, (F.obj X₁).Additive] (n : ℤ)

/-- The isomorphism `F(K, L⟦n⟧) ≅ F(K, L)⟦n⟧` is natural in both complexes. -/
@[reassoc]
lemma mapBifunctorShift₂Iso_hom_naturality {K K' : CochainComplex C₁ ℤ}
    {L L' : CochainComplex C₂ ℤ} [HasMapBifunctor K L F] [HasMapBifunctor K' L' F]
    (f : K ⟶ K') (g : L ⟶ L') :
    mapBifunctorMap f (g⟦n⟧') F (.up ℤ) ≫ (mapBifunctorShift₂Iso K' L' F n).hom =
      (mapBifunctorShift₂Iso K L F n).hom ≫ (mapBifunctorMap f g F (.up ℤ))⟦n⟧' := by
  ext i p q h
  simp [ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ _ (q + n) (i + n) rfl rfl,
    ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ _ (q + n) (i + n) rfl rfl]

end Shift₂

section Unitors

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C] [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The isomorphism `K⟦n⟧ ⊗ 𝟙 ≅ (K ⊗ 𝟙)⟦n⟧` is compatible with the right unitors. -/
@[reassoc]
lemma mapBifunctorShift₁Iso_hom_comp_rightUnitor (K : CochainComplex C ℤ) (n : ℤ) :
    (mapBifunctorShift₁Iso K (𝟙_ (CochainComplex C ℤ)) (MonoidalCategory.curriedTensor C) n).hom ≫
      (ρ_ K).hom⟦n⟧' = (ρ_ (K⟦n⟧)).hom := by
  ext i p q h
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = i := (add_zero p).symm.trans h
    simp only [comp_f, ι_mapBifunctorShift₁Iso_hom_f_add_assoc, ι_rightUnitor_hom_f (K⟦n⟧) p]
    exact ι_rightUnitor_hom_f K (p + n)
  · exact ((MonoidalCategory.tensorLeft (K.X (p + n))).map_isZero
      (isZero_single_obj_X _ _ _ _ hq)).eq_of_src _ _

/-- The isomorphism `𝟙 ⊗ L⟦n⟧ ≅ (𝟙 ⊗ L)⟦n⟧` is compatible with the left unitors: the summand
`𝟙 ⊗ L` lies in first degree `0`, where the isomorphism has no sign. -/
@[reassoc]
lemma mapBifunctorShift₂Iso_hom_comp_leftUnitor (L : CochainComplex C ℤ) (n : ℤ) :
    (mapBifunctorShift₂Iso (𝟙_ (CochainComplex C ℤ)) L (MonoidalCategory.curriedTensor C) n).hom ≫
      (λ_ L).hom⟦n⟧' = (λ_ (L⟦n⟧)).hom := by
  ext i p q h
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = i := (zero_add q).symm.trans h
    rw [comp_f, ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ n 0 q q (zero_add q) (q + n) (q + n) rfl
      rfl, ι_leftUnitor_hom_f (L⟦n⟧) q]
    simpa [shiftFunctorObjXIso] using ι_leftUnitor_hom_f L (q + n)
  · exact ((MonoidalCategory.tensorRight (L.X (q + n))).map_isZero
      (isZero_single_obj_X _ _ _ _ hp)).eq_of_src _ _

end Unitors

end CochainComplex

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ : GradedObject ℤ D, GradedObject.HasTensor X₁ X₂]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The comparison `F K ⊗ F L ≅ F (K ⊗ L)` commutes with shifts of `K`. -/
lemma mapBifunctorShift₁Iso_hom_comp_mapCochainTensorIso (K L : CochainComplex C ℤ) (n : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K ▷
        (F.mapHomologicalComplex (.up ℤ)).obj L) ≫
      (CochainComplex.mapBifunctorShift₁Iso ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) (MonoidalCategory.curriedTensor D) n).hom ≫
        (F.mapCochainTensorIso K L).hom⟦n⟧' =
      (F.mapCochainTensorIso (K⟦n⟧) L).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).map
          (CochainComplex.mapBifunctorShift₁Iso K L (MonoidalCategory.curriedTensor C) n).hom ≫
          ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app (K ⊗ L) := by
  ext i
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  -- The isomorphism `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` is the identity on the summand `K.X (p + n) ⊗ L.X q`,
  -- before and after applying `F`.
  have hR := congrArg F.map
    (CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add K L (MonoidalCategory.curriedTensor C) n
      p q i h)
  rw [F.map_comp] at hR
  simp only [comp_f, Functor.comp_obj, mapCochainTensorIso_hom_f,
    mapHomologicalComplex_commShiftIso_hom_app_f, ι_whiskerRight_assoc,
    MonoidalCategory.id_whiskerRight, Category.id_comp,
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add_assoc, CochainComplex.shiftFunctor_map_f',
    ι_mapCochainTensorXIso_hom, ι_mapCochainTensorXIso_hom_assoc, mapHomologicalComplex_map_f]
  rw [reassoc_of% hR]
  -- The identity is that of `F.obj ((K ⊗ L).X (i + n))`, which is the target of the summand
  -- inclusion only up to unfolding the monoidal tensor product, so `simp` cannot remove it.
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

end CategoryTheory.Functor
