/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Shift
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry

/-!
# Shifts and tensor products of cochain complexes

For a bifunctor `F`, Mathlib's `CochainComplex.mapBifunctorShift₁Iso` and
`CochainComplex.mapBifunctorShift₂Iso` identify the total complexes of `F(K⟦n⟧, L)` and
`F(K, L⟦n⟧)` with the shift by `n` of the total complex of `F(K, L)`. The first is the identity on
each summand `F(K.X p, L.X q)` (`CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add`), and the second
is multiplication by `(-1) ^ (p * n)` there. This file proves, for the tensor product of cochain
complexes, that they are the identity for the shift by `0`, that they are compatible with the
unitors on the side which is not shifted, that the first is compatible with the associators, and
that it commutes with the comparison `F K ⊗ F L ≅ F (K ⊗ L)` of an additive monoidal functor `F`.

## Main declarations

* `CochainComplex.mapBifunctorShift₁Iso_hom_comp_rightUnitor`,
  `CochainComplex.mapBifunctorShift₂Iso_hom_comp_leftUnitor`: compatibility with the unitors.
* `CochainComplex.mapBifunctorShift₁Iso_hom_comp_associator`: compatibility with the associators.
* `CochainComplex.mapBifunctorShift₁Iso_curriedTensor_zero_hom`,
  `CochainComplex.mapBifunctorShift₂Iso_curriedTensor_zero_hom`: the shift by `0`.
* `CategoryTheory.Functor.mapBifunctorShift₁Iso_hom_comp_mapCochainTensorIso`: compatibility with
  the tensor comparison of an additive monoidal functor.
* `CochainComplex.mapBifunctorShift₂Iso_hom_comp_tensorBraiding_hom_shift`,
  `CochainComplex.mapBifunctorShift₁Iso_hom_comp_tensorBraiding_hom_shift`: the Koszul braiding
  exchanges the two shift comparisons.

## Koszul braiding and shifts

For cochain complexes over a braided monoidal preadditive category with biadditive
tensor product, the Koszul braiding exchanges the two shift comparisons whenever the
total tensor products exist in both orders. The Koszul sign comes from the flip of the tensor
bifunctor, whose compatibility with shifts is
`CochainComplex.mapBifunctorShift₂Iso_hom_comp_mapBifunctorFlipIso_inv_shift`.
The remaining map acts on each summand by the braiding in the coefficient category.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

namespace CochainComplex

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
    simpa only [comp_f, ι_mapBifunctorShift₁Iso_hom_f_add_assoc, ι_rightUnitor_hom_f (K⟦n⟧) p,
      CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctor_obj_X']
      using ι_rightUnitor_hom_f K (p + n)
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

section Associator

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C] [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

-- The hypotheses are the values on a homogeneous summand of the five maps in
-- `mapBifunctorShift₁Iso_hom_comp_associator`.
omit [Preadditive C] [HasZeroObject C] [MonoidalCategory C] in
private lemma comp_eq_of_summands_aux {A₀ A₁ A₂ B₁ B₂ B₃ B₄ D₁ D₂ D₃ : C}
    {i : A₀ ⟶ A₁} {i' : A₁ ⟶ B₁} {x : B₁ ⟶ B₂} {y : B₂ ⟶ B₃} {z : B₃ ⟶ B₄}
    {x' : A₁ ⟶ A₂} {i₂ : A₂ ⟶ B₂} {k : A₀ ⟶ A₂} {k' : A₂ ⟶ B₃}
    {a : A₀ ⟶ D₁} {l : D₁ ⟶ D₂} {l' : D₂ ⟶ D₃} {u : B₁ ⟶ D₃} {v : D₃ ⟶ B₄} {l'' : D₂ ⟶ B₄}
    (h₁ : i' ≫ x = x' ≫ i₂) (h₂ : i ≫ x' = k) (h₃ : i₂ ≫ y = k')
    (h₄ : k ≫ k' ≫ z = a ≫ l ≫ l'') (h₅ : i ≫ i' ≫ u = a ≫ l ≫ l') (h₆ : l' ≫ v = l'') :
    (i ≫ i') ≫ x ≫ y ≫ z = (i ≫ i') ≫ u ≫ v := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, reassoc_of% h₅, h₆]

/-- The isomorphism `K⟦n⟧ ⊗ L ≅ (K ⊗ L)⟦n⟧` is compatible with the associators: shifting the first
factor of a triple tensor product does not depend on the bracketing. -/
@[reassoc]
lemma mapBifunctorShift₁Iso_hom_comp_associator (K L M : CochainComplex C ℤ) (n : ℤ) :
    (mapBifunctorShift₁Iso K L (MonoidalCategory.curriedTensor C) n).hom ▷ M ≫
        (mapBifunctorShift₁Iso (K ⊗ L) M (MonoidalCategory.curriedTensor C) n).hom ≫
          (α_ K L M).hom⟦n⟧' =
      (α_ (K⟦n⟧) L M).hom ≫
        (mapBifunctorShift₁Iso K (L ⊗ M) (MonoidalCategory.curriedTensor C) n).hom := by
  ext j
  refine mapBifunctor₁₂.hom_ext fun p q r h ↦ ?_
  have h : p + q + r = j := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight (K⟦n⟧) L M p q r (p + q) j rfl h]
  exact comp_eq_of_summands_aux
    (ι_whiskerRight (mapBifunctorShift₁Iso K L (MonoidalCategory.curriedTensor C) n).hom M
      (p + q) r j h)
    ((MonoidalCategory.comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ M.X r)
      (ι_mapBifunctorShift₁Iso_hom_f_add K L (MonoidalCategory.curriedTensor C) n p q _ rfl)))
    (ι_mapBifunctorShift₁Iso_hom_f_add (K ⊗ L) M (MonoidalCategory.curriedTensor C) n
      (p + q) r j h)
    (ι_ι_associator_hom K L M (p + n) q r (p + q + n) (q + r) (j + n) (by lia) rfl (by lia)
      (by lia))
    (ι_ι_associator_hom (K⟦n⟧) L M p q r (p + q) (q + r) j rfl rfl h (by lia))
    (ι_mapBifunctorShift₁Iso_hom_f_add K (L ⊗ M) (MonoidalCategory.curriedTensor C) n
      p (q + r) j (by lia))

end Associator

section Zero

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (K L : CochainComplex C ℤ)

/-- For the shift by `0`, the isomorphism `K⟦0⟧ ⊗ L ≅ (K ⊗ L)⟦0⟧` is the identity of `K ⊗ L`, up to
the identification of the shift by `0` with the identity functor. -/
lemma mapBifunctorShift₁Iso_curriedTensor_zero_hom :
    (mapBifunctorShift₁Iso K L (MonoidalCategory.curriedTensor C) 0).hom =
      (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app K ▷ L ≫
        (shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app (K ⊗ L) := by
  rw [mapBifunctorShift₁Iso_zero_hom, whiskerRight_eq_mapBifunctorMap]
  -- `K ⊗ L` is by definition the total complex `mapBifunctor K L (curriedTensor C)`.
  rfl

/-- For the shift by `0`, the isomorphism `K ⊗ L⟦0⟧ ≅ (K ⊗ L)⟦0⟧` is the identity of `K ⊗ L`, up to
the identification of the shift by `0` with the identity functor. -/
lemma mapBifunctorShift₂Iso_curriedTensor_zero_hom :
    (mapBifunctorShift₂Iso K L (MonoidalCategory.curriedTensor C) 0).hom =
      K ◁ (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app L ≫
        (shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app (K ⊗ L) := by
  rw [mapBifunctorShift₂Iso_zero_hom, whiskerLeft_eq_mapBifunctorMap]
  -- `K ⊗ L` is by definition the total complex `mapBifunctor K L (curriedTensor C)`.
  rfl

end Zero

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

namespace CochainComplex

section Braiding

open MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- Braiding after the right-variable shift comparison gives the left-variable
comparison after braiding. -/
@[reassoc]
lemma mapBifunctorShift₂Iso_hom_comp_tensorBraiding_hom_shift (K L : CochainComplex C ℤ)
    [HasTensor K L] [HasTensor L K] (m : ℤ) :
    (mapBifunctorShift₂Iso K L (curriedTensor C) m).hom ≫ (tensorBraiding K L).hom⟦m⟧' =
      (tensorBraiding K (L⟦m⟧)).hom ≫ (mapBifunctorShift₁Iso L K (curriedTensor C) m).hom := by
  -- Factor the braiding through the signed flip, then cancel the flip on the shifted inputs.
  rw [← Iso.inv_hom_id_assoc (mapBifunctorFlipIso K L (curriedTensor C) (.up ℤ))
    (tensorBraiding K L).hom, Functor.map_comp,
    mapBifunctorShift₂Iso_hom_comp_mapBifunctorFlipIso_inv_shift_assoc]
  rw [Iso.inv_comp_eq, ← Category.assoc]
  -- On each flipped summand the first shift just reindexes q as q + m.
  ext j q p h
  simp [shiftFunctorObjXIso, ι_mapBifunctorShift₁Iso_hom_f L K _ m q p j h _ _ rfl rfl,
    ι_mapBifunctorShift₁Iso_hom_f_assoc L K _ m q p j h _ _ rfl rfl,
    ιTensorObj, ιMapBifunctor, smul_smul]

/-- Braiding after the left-variable shift comparison gives the right-variable
comparison after braiding. -/
@[reassoc]
lemma mapBifunctorShift₁Iso_hom_comp_tensorBraiding_hom_shift (K L : CochainComplex C ℤ)
    [HasTensor K L] [HasTensor L K] (m : ℤ) :
    (mapBifunctorShift₁Iso K L (curriedTensor C) m).hom ≫ (tensorBraiding K L).hom⟦m⟧' =
      (tensorBraiding (K⟦m⟧) L).hom ≫ (mapBifunctorShift₂Iso L K (curriedTensor C) m).hom := by
  ext j p q h
  have h' : q + p = j := (add_comm q p).trans h
  -- Both sides are the braiding of `K.X (p + m)` and `L.X q`, with the sign `(-1)^((p + m) * q)`.
  simp [shiftFunctorObjXIso, ι_mapBifunctorShift₁Iso_hom_f_assoc K L _ m p q j h _ _ rfl rfl,
    ι_mapBifunctorShift₂Iso_hom_f L K _ m q p j h' _ _ rfl rfl, ιTensorObj, ιMapBifunctor,
    smul_smul, add_mul, Int.negOnePow_add, mul_comm q m]

end Braiding

end CochainComplex
