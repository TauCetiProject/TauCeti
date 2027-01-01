/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Additive monoidal functors and tensor products of cochain complexes

Let `F` be an additive lax monoidal functor whose tensorators `F X ⊗ F Y ⟶ F (X ⊗ Y)` are
invertible. If `F` preserves the coproducts indexed by the antidiagonals of `ℤ × ℤ`, then it
commutes with tensor products of unbounded cochain complexes. The unit comparison `𝟙_ D ⟶ F (𝟙_ C)`
need not be invertible: restriction of scalars from a localization `S⁻¹R` to `R` is an example.
The comparison uses the tensorator on each homogeneous summand.
It preserves the Koszul signs in Mathlib's tensor differential.
If `F` is monoidal, so that the unit comparison is invertible too, then the comparison of the
unit complexes makes it compatible with the unitors. If `F` is lax braided, then the comparison is
compatible with the Koszul braidings (`Functor.mapCochainTensorIso_hom_tensorBraiding`).

The construction uses the tensorator `Functor.LaxMonoidal.μ`, the coproduct comparison
`Limits.PreservesCoproduct.iso`, and the summand differential formula
`HomologicalComplex.ιTensorObj_tensor_d`.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CategoryTheory.Functor

noncomputable section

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
  (F : C ⥤ D) [F.Additive]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

section Tensor

variable [F.LaxMonoidal] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

-- These instances bridge the graded tensor and explicit antidiagonal presentations
-- for this comparison and its summand computation rule.
attribute [local instance] HomologicalComplex.hasCoproduct_diagonal

private instance hasCoproductMapCochainTensor (K L : CochainComplex C ℤ) (n : ℤ) :
    HasCoproduct (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
      F.obj (K.X pq.val.1) ⊗ F.obj (L.X pq.val.2)) :=
  (inferInstance : GradedObject.HasTensor
    (fun p ↦ F.obj (K.X p)) (fun q ↦ F.obj (L.X q))) n

private def mapCochainTensorSummandsIso (K L : CochainComplex C ℤ) (n : ℤ) :
    Discrete.functor (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
      F.obj (K.X pq.val.1) ⊗ F.obj (L.X pq.val.2)) ≅
    Discrete.functor (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
      F.obj (K.X pq.val.1 ⊗ L.X pq.val.2)) :=
  Discrete.natIso (fun pq ↦ asIso (LaxMonoidal.μ F (K.X pq.as.val.1) (L.X pq.as.val.2)))

private instance hasCoproductMappedCochainTensor (K L : CochainComplex C ℤ) (n : ℤ) :
    HasCoproduct (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
      F.obj (K.X pq.val.1 ⊗ L.X pq.val.2)) :=
  hasColimit_of_iso (F.mapCochainTensorSummandsIso K L n).symm

/-- The degreewise tensor comparison for an additive lax monoidal functor with invertible
tensorators, formed by applying the tensorator to every summand of the tensor product. -/
def mapCochainTensorXIso (K L : CochainComplex C ℤ) (n : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj K) ⊗
      ((F.mapHomologicalComplex (.up ℤ)).obj L)).X n ≅ F.obj ((K ⊗ L).X n) :=
  (@HasColimit.isoOfNatIso _ _ _ _ _ _
    (hasCoproductMapCochainTensor F K L n) (hasCoproductMappedCochainTensor F K L n)
    (F.mapCochainTensorSummandsIso K L n)) ≪≫
    (PreservesCoproduct.iso F
      (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦ K.X pq.val.1 ⊗ L.X pq.val.2)).symm

/-- On a homogeneous summand the forward comparison is the monoidal tensor comparison,
followed by the image of the inclusion. -/
@[reassoc (attr := simp)]
lemma ι_mapCochainTensorXIso_hom (K L : CochainComplex C ℤ) (p q n : ℤ)
    (h : p + q = n) :
    ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) p q n h ≫
        (F.mapCochainTensorXIso K L n).hom =
      LaxMonoidal.μ F (K.X p) (L.X q) ≫ F.map (ιTensorObj K L p q n h) := by
  -- Express both tensor inclusions over the explicit antidiagonal: rewriting across
  -- the complex-shape index and its definitionally equal subtype otherwise fails.
  change Sigma.ι
      (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
        F.obj (K.X pq.val.1) ⊗ F.obj (L.X pq.val.2)) ⟨(p, q), h⟩ ≫
      ((HasColimit.isoOfNatIso (F.mapCochainTensorSummandsIso K L n)).hom ≫
        (PreservesCoproduct.iso F
          (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
            K.X pq.val.1 ⊗ L.X pq.val.2)).inv) =
      LaxMonoidal.μ F (K.X p) (L.X q) ≫ F.map (Sigma.ι
        (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} ↦
          K.X pq.val.1 ⊗ L.X pq.val.2) ⟨(p, q), h⟩)
  rw [PreservesCoproduct.iso_inv, HasColimit.ι_isoOfNatIso_hom_assoc,
    ι_comp_sigmaComparison]
  simp only [mapCochainTensorSummandsIso, Discrete.natIso_hom_app, asIso_hom]

/-- On the image of a homogeneous summand the inverse comparison uses the inverse of the
tensorator, which for a monoidal functor is `OplaxMonoidal.δ F`. -/
@[reassoc (attr := simp)]
lemma map_ι_mapCochainTensorXIso_inv (K L : CochainComplex C ℤ) (p q n : ℤ)
    (h : p + q = n) :
    F.map (ιTensorObj K L p q n h) ≫ (F.mapCochainTensorXIso K L n).inv =
      CategoryTheory.inv (LaxMonoidal.μ F (K.X p) (L.X q)) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj L) p q n h := by
  rw [Iso.comp_inv_eq, Category.assoc, ι_mapCochainTensorXIso_hom]
  simp

private lemma mapCochainTensorXIso_hom_comm (K L : CochainComplex C ℤ) (n : ℤ) :
    (F.mapCochainTensorXIso K L n).hom ≫ F.map ((K ⊗ L).d n (n + 1)) =
      (((F.mapHomologicalComplex (.up ℤ)).obj K) ⊗
        ((F.mapHomologicalComplex (.up ℤ)).obj L)).d n (n + 1) ≫
          (F.mapCochainTensorXIso K L (n + 1)).hom := by
  apply mapBifunctor.hom_ext
  intro p q h
  rw [ι_mapCochainTensorXIso_hom_assoc, ← F.map_comp,
    ιTensorObj_tensor_d, ιTensorObj_tensor_d_assoc]
  simp only [F.map_add, F.map_units_smul, F.map_comp,
    Preadditive.comp_add, Linear.comp_units_smul, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, ι_mapCochainTensorXIso_hom,
    mapHomologicalComplex_obj_d, mapHomologicalComplex_obj_X,
    LaxMonoidal.μ_natural_left_assoc, LaxMonoidal.μ_natural_right_assoc]

/-- An additive lax monoidal functor with invertible tensorators which preserves the antidiagonal
coproducts commutes with the tensor product of arbitrary integer-indexed cochain complexes. -/
def mapCochainTensorIso (K L : CochainComplex C ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K) ⊗
        ((F.mapHomologicalComplex (.up ℤ)).obj L) ≅
      (F.mapHomologicalComplex (.up ℤ)).obj (K ⊗ L) :=
  Hom.isoOfComponents (F.mapCochainTensorXIso K L) (fun i j hij ↦ by
    obtain rfl : j = i + 1 := ((ComplexShape.up_Rel _ _ _).mp hij).symm
    exact F.mapCochainTensorXIso_hom_comm K L i)

/-- The degree-`n` component of the forward cochain comparison is the degreewise tensor
comparison `mapCochainTensorXIso`. -/
@[simp]
lemma mapCochainTensorIso_hom_f (K L : CochainComplex C ℤ) (n : ℤ) :
    (F.mapCochainTensorIso K L).hom.f n = (F.mapCochainTensorXIso K L n).hom :=
  (rfl)

/-- The degree-`n` component of the inverse cochain comparison is the inverse degreewise
tensor comparison `mapCochainTensorXIso`. -/
@[simp]
lemma mapCochainTensorIso_inv_f (K L : CochainComplex C ℤ) (n : ℤ) :
    (F.mapCochainTensorIso K L).inv.f n = (F.mapCochainTensorXIso K L n).inv :=
  (rfl)

/-- The cochain tensor comparison is natural in both complexes. -/
@[reassoc]
lemma mapCochainTensorIso_hom_naturality {K₁ K₂ L₁ L₂ : CochainComplex C ℤ}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) :
    ((F.mapHomologicalComplex (.up ℤ)).map f ⊗ₘ
        (F.mapHomologicalComplex (.up ℤ)).map g) ≫ (F.mapCochainTensorIso K₂ L₂).hom =
      (F.mapCochainTensorIso K₁ L₁).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).map (f ⊗ₘ g) := by
  ext n
  apply mapBifunctor.hom_ext
  intro p q h
  simp only [comp_f, mapCochainTensorIso_hom_f, tensorHom_eq_mapBifunctorMap,
    mapHomologicalComplex_map_f, ι_mapBifunctorMap_assoc,
    ι_mapCochainTensorXIso_hom, ι_mapCochainTensorXIso_hom_assoc,
    ← F.map_comp, ι_mapBifunctorMap]
  simp [LaxMonoidal.μ_natural_left_assoc,
    LaxMonoidal.μ_natural_right_assoc]

/-- The tensor comparison as a natural isomorphism of bifunctors on unbounded cochain
complexes. Uncurrying uses the existing bifunctor on complexes and requires no extra
hypotheses about tensor products of four graded objects. -/
def mapCochainTensorNatIso :
    (F.mapHomologicalComplex (.up ℤ)).prod (F.mapHomologicalComplex (.up ℤ)) ⋙
        uncurry.obj (curriedTensor D).map₂CochainComplex ≅
      uncurry.obj (curriedTensor C).map₂CochainComplex ⋙ F.mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (fun KL ↦ F.mapCochainTensorIso KL.1 KL.2) (fun {KL MN} fg ↦ by
    dsimp only [comp_map, prod_map, uncurry_obj_map, map₂HomologicalComplex_map_app,
      map₂HomologicalComplex_obj_map]
    dsimp only [comp_obj, prod_obj, uncurry_obj_obj, map₂HomologicalComplex_obj_obj]
    simp only [← tensorHom_eq_mapBifunctorMap]
    have hf := F.mapCochainTensorIso_hom_naturality fg.1 (𝟙 KL.2)
    have hg := F.mapCochainTensorIso_hom_naturality (𝟙 MN.1) fg.2
    simp only [Functor.map_id] at hf hg
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, ← Functor.map_comp])

/-- The forward natural comparison evaluated at a pair of complexes. -/
@[simp]
lemma mapCochainTensorNatIso_hom_app (K L : CochainComplex C ℤ) :
    F.mapCochainTensorNatIso.hom.app (K, L) = (F.mapCochainTensorIso K L).hom :=
  (rfl)

/-- The inverse natural comparison evaluated at a pair of complexes. -/
@[simp]
lemma mapCochainTensorNatIso_inv_app (K L : CochainComplex C ℤ) :
    F.mapCochainTensorNatIso.inv.app (K, L) = (F.mapCochainTensorIso K L).inv :=
  (rfl)

section Curried

variable [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The tensor comparison as an isomorphism between curried bifunctors, formed with the
monoidal categories of unbounded cochain complexes. -/
def mapCochainTensorCurriedIso :
    (((whiskeringLeft₂ (CochainComplex D ℤ)).obj (F.mapHomologicalComplex (.up ℤ))).obj
      (F.mapHomologicalComplex (.up ℤ))).obj (curriedTensor (CochainComplex D ℤ)) ≅
    curriedTensor (CochainComplex C ℤ) ⋙
      (whiskeringRight _ _ _).obj (F.mapHomologicalComplex (.up ℤ)) :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (F.mapCochainTensorIso K) fun g ↦ by
      simpa using F.mapCochainTensorIso_hom_naturality (𝟙 K) g)
    fun f ↦ by
      ext L : 2
      simpa using F.mapCochainTensorIso_hom_naturality f (𝟙 L)

/-- The components of the forward curried comparison. -/
@[simp]
lemma mapCochainTensorCurriedIso_hom_app_app (K L : CochainComplex C ℤ) :
    (F.mapCochainTensorCurriedIso.hom.app K).app L = (F.mapCochainTensorIso K L).hom :=
  (rfl)

/-- The components of the inverse curried comparison. -/
@[simp]
lemma mapCochainTensorCurriedIso_inv_app_app (K L : CochainComplex C ℤ) :
    (F.mapCochainTensorCurriedIso.inv.app K).app L = (F.mapCochainTensorIso K L).inv :=
  (rfl)

end Curried

end Tensor

section Unit

variable [F.Monoidal]

/-- The unit complex is the image of the unit complex under the degreewise functor of a
monoidal functor. In degree `0` this is the unit comparison of the functor. -/
def mapCochainUnitIso :
    𝟙_ (CochainComplex D ℤ) ≅ (F.mapHomologicalComplex (.up ℤ)).obj (𝟙_ (CochainComplex C ℤ)) :=
  (single D (.up ℤ) 0).mapIso (Monoidal.εIso F) ≪≫
    (singleMapHomologicalComplex F (.up ℤ) 0).symm.app (𝟙_ C)

/-- The comparison of unit complexes is the unit comparison of `F`, placed in degree `0`,
followed by the comparison of single complexes. -/
lemma mapCochainUnitIso_hom :
    F.mapCochainUnitIso.hom = (single D (.up ℤ) 0).map (LaxMonoidal.ε F) ≫
      (singleMapHomologicalComplex F (.up ℤ) 0).inv.app (𝟙_ C) :=
  (rfl)

/-- The inverse comparison of unit complexes is the comparison of single complexes, followed by
the inverse unit comparison of `F`, placed in degree `0`. -/
lemma mapCochainUnitIso_inv :
    F.mapCochainUnitIso.inv = (singleMapHomologicalComplex F (.up ℤ) 0).hom.app (𝟙_ C) ≫
      (single D (.up ℤ) 0).map (OplaxMonoidal.η F) :=
  (rfl)

/-- The component of the comparison of unit complexes in degree `0`. -/
@[simp]
lemma mapCochainUnitIso_hom_f_zero :
    F.mapCochainUnitIso.hom.f 0 = (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).hom ≫
      LaxMonoidal.ε F ≫ F.map (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv := by
  simp [mapCochainUnitIso_hom, single_map_f_self]

variable [∀ n : ℤ, PreservesColimitsOfShape
  (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The cochain tensor comparison is compatible with the left unitors. -/
@[reassoc]
lemma mapCochainTensorIso_left_unitality (K : CochainComplex C ℤ) :
    F.mapCochainUnitIso.hom ▷ (F.mapHomologicalComplex (.up ℤ)).obj K ≫
        (F.mapCochainTensorIso (𝟙_ _) K).hom ≫ (F.mapHomologicalComplex (.up ℤ)).map (λ_ K).hom =
      (λ_ ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom := by
  -- Compare the inverse unitors, whose components factor through one summand.
  have h : (λ_ ((F.mapHomologicalComplex (.up ℤ)).obj K)).inv ≫ F.mapCochainUnitIso.hom ▷ _ ≫
      (F.mapCochainTensorIso (𝟙_ _) K).hom = (F.mapHomologicalComplex (.up ℤ)).map (λ_ K).inv := by
    ext n
    simp only [comp_f, leftUnitor_inv_f, Category.assoc, mapHomologicalComplex_map_f,
      mapCochainTensorIso_hom_f, ι_whiskerRight_assoc, ι_mapCochainTensorXIso_hom,
      mapCochainUnitIso_hom_f_zero, F.map_comp]
    simp only [comp_whiskerRight, mapHomologicalComplex_obj_X, Category.assoc,
      inv_hom_whiskerRight_assoc]
    -- `(𝟙_ _).X 0` is by definition the term of degree `0` of a single complex.
    exact (congr((λ_ _).inv ≫ LaxMonoidal.ε F ▷ _ ≫ $(LaxMonoidal.μ_natural_left_assoc F
      (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv (K.X n) _))).trans
      (LaxMonoidal.left_unitality_inv_assoc F _ _)
  rw [← cancel_epi (λ_ _).inv, reassoc_of% h, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, Iso.inv_hom_id]

/-- The cochain tensor comparison is compatible with the right unitors. -/
@[reassoc]
lemma mapCochainTensorIso_right_unitality (K : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj K ◁ F.mapCochainUnitIso.hom ≫
        (F.mapCochainTensorIso K (𝟙_ _)).hom ≫ (F.mapHomologicalComplex (.up ℤ)).map (ρ_ K).hom =
      (ρ_ ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom := by
  -- Compare the inverse unitors, whose components factor through one summand.
  have h : (ρ_ ((F.mapHomologicalComplex (.up ℤ)).obj K)).inv ≫ _ ◁ F.mapCochainUnitIso.hom ≫
      (F.mapCochainTensorIso K (𝟙_ _)).hom = (F.mapHomologicalComplex (.up ℤ)).map (ρ_ K).inv := by
    ext n
    simp only [comp_f, rightUnitor_inv_f, Category.assoc, mapHomologicalComplex_map_f,
      mapCochainTensorIso_hom_f, ι_whiskerLeft_assoc, ι_mapCochainTensorXIso_hom,
      mapCochainUnitIso_hom_f_zero, F.map_comp]
    simp only [MonoidalCategory.whiskerLeft_comp, mapHomologicalComplex_obj_X, Category.assoc,
      whiskerLeft_inv_hom_assoc]
    -- `(𝟙_ _).X 0` is by definition the term of degree `0` of a single complex.
    exact (congr((ρ_ _).inv ≫ _ ◁ LaxMonoidal.ε F ≫ $(LaxMonoidal.μ_natural_right_assoc F
      (K.X n) (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv _))).trans
      (LaxMonoidal.right_unitality_inv_assoc F _ _)
  rw [← cancel_epi (ρ_ _).inv, reassoc_of% h, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, Iso.inv_hom_id]

end Unit

section Braided

variable [BraidedCategory C] [BraidedCategory D] [F.LaxBraided]
  [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The cochain tensor comparison of a lax braided functor intertwines the signed interchanges
`HomologicalComplex.tensorBraiding`, which are the Koszul braidings of cochain complexes. -/
@[reassoc]
lemma mapCochainTensorIso_hom_tensorBraiding (K L : CochainComplex C ℤ) :
    (F.mapCochainTensorIso K L).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).map (tensorBraiding K L).hom =
      (tensorBraiding ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj L)).hom ≫ (F.mapCochainTensorIso L K).hom := by
  ext n
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  simp only [comp_f, mapCochainTensorIso_hom_f, mapHomologicalComplex_map_f]
  rw [ι_mapCochainTensorXIso_hom_assoc, ← F.map_comp, ιTensorObj_tensorBraiding_hom_f,
    ιTensorObj_tensorBraiding_hom_f_assoc, F.map_units_smul, F.map_comp]
  simp [LaxBraided.braided_assoc]

end Braided

end

end CategoryTheory.Functor
