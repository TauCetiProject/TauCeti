/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Linear.LinearFunctor
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Additive monoidal functors and tensor products of cochain complexes

Let `F` be an additive lax monoidal functor whose tensorators `F X ⊗ F Y ⟶ F (X ⊗ Y)` are
invertible. If `F` preserves the coproducts indexed by the antidiagonals of `ℤ × ℤ`, then it
commutes with tensor products of unbounded cochain complexes. The unit comparison `𝟙_ D ⟶ F (𝟙_ C)`
need not be invertible: restriction of scalars from a localization `S⁻¹R` to `R` is an example.
The comparison uses the tensorator on each homogeneous summand.
It preserves the Koszul signs in Mathlib's tensor differential.
If `F` is monoidal, so that the unit comparison is invertible too, then the comparison of the
unit complexes makes it compatible with the unitors. It is compatible with the associators, so `F`
induces a monoidal functor on unbounded cochain complexes
(`Functor.mapHomologicalComplexMonoidal`), and a monoidal natural transformation induces a monoidal
one (`NatTrans.isMonoidal_mapHomologicalComplex`), compatibly with identities and composites
(`Functor.isMonoidal_mapHomologicalComplexIdIso_hom`,
`Functor.isMonoidal_mapHomologicalComplexCompIso_hom`). If `F` is lax braided, then the comparison
is compatible with the Koszul braidings (`Functor.mapCochainTensorIso_hom_tensorBraiding`); if `F`
is braided, then so is the functor on complexes (`Functor.mapHomologicalComplexBraided`).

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

section Associativity

-- The associators of complexes need the tensor products of four graded objects.
attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

/-- The cochain tensor comparison is compatible with the associators. -/
@[reassoc]
lemma mapCochainTensorIso_associativity (K L M : CochainComplex C ℤ) :
    (F.mapCochainTensorIso K L).hom ▷ (F.mapHomologicalComplex (.up ℤ)).obj M ≫
        (F.mapCochainTensorIso (K ⊗ L) M).hom ≫
          (F.mapHomologicalComplex (.up ℤ)).map (α_ K L M).hom =
      (α_ ((F.mapHomologicalComplex (.up ℤ)).obj K) ((F.mapHomologicalComplex (.up ℤ)).obj L)
          ((F.mapHomologicalComplex (.up ℤ)).obj M)).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).obj K ◁ (F.mapCochainTensorIso L M).hom ≫
          (F.mapCochainTensorIso K (L ⊗ M)).hom := by
  ext n
  refine mapBifunctor₁₂.hom_ext fun a b c h ↦ ?_
  -- `ComplexShape.r` for `.up ℤ` is the sum of the three degrees, by definition.
  replace h : a + b + c = n := h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ a b c (a + b) n rfl h]
  -- Both sides are computed on the summand `F K^a ⊗ F L^b ⊗ F M^c`, where the comparisons of
  -- `K ⊗ L` and of `L ⊗ M` are whiskered tensorators of `F`.
  have hl : ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) a b (a + b) rfl ▷ F.obj (M.X c) ≫
      (F.mapCochainTensorXIso K L (a + b)).hom ▷ F.obj (M.X c) ≫
        LaxMonoidal.μ F ((K ⊗ L).X (a + b)) (M.X c) =
      LaxMonoidal.μ F (K.X a) (L.X b) ▷ F.obj (M.X c) ≫ LaxMonoidal.μ F (K.X a ⊗ L.X b) (M.X c) ≫
        F.map (ιTensorObj K L a b (a + b) rfl ▷ M.X c) := by
    have h' := congr($(F.ι_mapCochainTensorXIso_hom K L a b (a + b) rfl) ▷ F.obj (M.X c))
    rw [comp_whiskerRight, comp_whiskerRight] at h'
    rw [reassoc_of% h']
    -- `K ⊗ L` is by definition the complex `tensorObj K L`, in which the summand is included.
    exact congr(_ ≫ $(LaxMonoidal.μ_natural_left F _ _))
  have hr : F.obj (K.X a) ◁ ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj L)
        ((F.mapHomologicalComplex (.up ℤ)).obj M) b c (b + c) rfl ≫
      F.obj (K.X a) ◁ (F.mapCochainTensorXIso L M (b + c)).hom ≫
        LaxMonoidal.μ F (K.X a) ((L ⊗ M).X (b + c)) =
      F.obj (K.X a) ◁ LaxMonoidal.μ F (L.X b) (M.X c) ≫ LaxMonoidal.μ F (K.X a) (L.X b ⊗ M.X c) ≫
        F.map (K.X a ◁ ιTensorObj L M b c (b + c) rfl) := by
    have h' := congr(F.obj (K.X a) ◁ $(F.ι_mapCochainTensorXIso_hom L M b c (b + c) rfl))
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h'
    rw [reassoc_of% h']
    -- `L ⊗ M` is by definition the complex `tensorObj L M`, in which the summand is included.
    exact congr(_ ≫ $(LaxMonoidal.μ_natural_right F _ _))
  simp only [comp_f, Category.assoc, mapHomologicalComplex_map_f, mapCochainTensorIso_hom_f,
    ι_whiskerRight_assoc]
  rw [ι_ι_associator_hom_assoc _ _ _ a b c (a + b) (b + c) n rfl rfl h (by omega),
    ι_whiskerLeft_assoc, mapCochainTensorIso_hom_f, ι_mapCochainTensorXIso_hom_assoc,
    ι_mapCochainTensorXIso_hom]
  dsimp only [mapHomologicalComplex_obj_X]
  rw [reassoc_of% hl, reassoc_of% hr, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    ι_ι_associator_hom K L M a b c (a + b) (b + c) n rfl rfl h (by omega),
    F.map_comp, LaxMonoidal.associativity_assoc]

end Associativity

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

section Monoidal

-- The monoidal structure on complexes needs the tensor products of four graded objects.
attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- **Additive monoidal functors are monoidal on complexes.** If an additive monoidal functor `F`
preserves the coproducts in the tensor product of cochain complexes, then the functor it induces on
unbounded cochain complexes is monoidal, by the comparisons `mapCochainUnitIso` and
`mapCochainTensorIso`. -/
instance mapHomologicalComplexMonoidal : (F.mapHomologicalComplex (.up ℤ)).Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := F.mapCochainUnitIso
      μIso := F.mapCochainTensorIso
      μIso_hom_natural_left f L := by
        simpa using F.mapCochainTensorIso_hom_naturality f (𝟙 L)
      μIso_hom_natural_right K g := by
        simpa using F.mapCochainTensorIso_hom_naturality (𝟙 K) g
      associativity := F.mapCochainTensorIso_associativity
      left_unitality K := (F.mapCochainTensorIso_left_unitality K).symm
      right_unitality K := (F.mapCochainTensorIso_right_unitality K).symm }

/-- The unit comparison of the functor induced on complexes is that of the unit complexes. -/
@[simp]
lemma mapHomologicalComplex_ε :
    LaxMonoidal.ε (F.mapHomologicalComplex (.up ℤ)) = F.mapCochainUnitIso.hom := (rfl)

/-- The inverse unit comparison of the functor induced on complexes is that of the unit
complexes. -/
@[simp]
lemma mapHomologicalComplex_η :
    OplaxMonoidal.η (F.mapHomologicalComplex (.up ℤ)) = F.mapCochainUnitIso.inv := (rfl)

/-- The tensorator of the functor induced on complexes is the cochain tensor comparison. -/
@[simp]
lemma mapHomologicalComplex_μ (K L : CochainComplex C ℤ) :
    LaxMonoidal.μ (F.mapHomologicalComplex (.up ℤ)) K L = (F.mapCochainTensorIso K L).hom := (rfl)

/-- The inverse tensorator of the functor induced on complexes is the inverse cochain tensor
comparison. -/
@[simp]
lemma mapHomologicalComplex_δ (K L : CochainComplex C ℤ) :
    OplaxMonoidal.δ (F.mapHomologicalComplex (.up ℤ)) K L = (F.mapCochainTensorIso K L).inv := (rfl)

/-- A monoidal natural transformation of additive monoidal functors induces a monoidal natural
transformation of the functors on cochain complexes. -/
instance _root_.CategoryTheory.NatTrans.isMonoidal_mapHomologicalComplex {F G : C ⥤ D}
    [F.Additive] [G.Additive] [F.Monoidal] [G.Monoidal]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) G]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] :
    NatTrans.IsMonoidal (NatTrans.mapHomologicalComplex τ (.up ℤ)) where
  unit := by
    rw [mapHomologicalComplex_ε, mapHomologicalComplex_ε]
    -- The unit complex is by definition the single complex of the unit, in degree `0`.
    refine from_single_hom_ext (c := .up ℤ) (j := 0) (A := 𝟙_ D) ?_
    have h : F.map (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv ≫ τ.app ((𝟙_ (CochainComplex C ℤ)).X 0) =
        τ.app (𝟙_ C) ≫ G.map (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv := τ.naturality _
    simp only [comp_f, mapCochainUnitIso_hom_f_zero, NatTrans.mapHomologicalComplex_app_f,
      Category.assoc]
    rw [h, NatTrans.IsMonoidal.unit_assoc]
  tensor K L := by
    ext n
    refine mapBifunctor.hom_ext fun p q h ↦ ?_
    simp only [mapHomologicalComplex_μ, comp_f, mapCochainTensorIso_hom_f,
      NatTrans.mapHomologicalComplex_app_f, ι_mapCochainTensorXIso_hom_assoc, ι_tensorHom_f_assoc,
      ι_mapCochainTensorXIso_hom]
    -- `K ⊗ L` is by definition the complex `tensorObj K L`, in which the summands are included.
    have hτ : F.map (ιTensorObj K L p q n h) ≫ τ.app ((K ⊗ L).X n) =
        τ.app (K.X p ⊗ L.X q) ≫ G.map (ιTensorObj K L p q n h) := τ.naturality _
    rw [hτ, NatTrans.IsMonoidal.tensor_assoc]

/-- The identification of the functor induced on cochain complexes by the identity with the identity
is monoidal. -/
instance isMonoidal_mapHomologicalComplexIdIso_hom :
    NatTrans.IsMonoidal (mapHomologicalComplexIdIso C (.up ℤ)).hom :=
  .of_tensor _ fun K L ↦ by
    ext n
    refine mapBifunctor.hom_ext fun p q h ↦ ?_
    simp

/-- For additive monoidal functors `F`, `G` and `H`, the isomorphism of functors on cochain
complexes induced by a monoidal isomorphism `F ⋙ G ≅ H` is monoidal. -/
instance isMonoidal_mapHomologicalComplexCompIso_hom {E : Type*} [Category* E] [Preadditive E]
    [MonoidalCategory E] [MonoidalPreadditive E] [HasZeroObject E]
    [∀ X₁ X₂ : GradedObject ℤ E, GradedObject.HasTensor X₁ X₂]
    [∀ X Y Z : GradedObject ℤ E, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
    [∀ X Y Z : GradedObject ℤ E, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) G]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) H]
    (e : F ⋙ G ≅ H) [NatTrans.IsMonoidal e.hom] :
    NatTrans.IsMonoidal (mapHomologicalComplexCompIso e (.up ℤ)).hom :=
  .of_tensor _ fun K L ↦ by
    ext n
    refine mapBifunctor.hom_ext fun p q h' ↦ ?_
    have h := NatTrans.IsMonoidal.tensor (τ := e.hom) (K.X p) (L.X q)
    simp only [LaxMonoidal.comp_μ, Category.assoc] at h
    simp only [LaxMonoidal.comp_μ, mapHomologicalComplex_μ, comp_f, mapCochainTensorIso_hom_f,
      mapHomologicalComplex_map_f, mapHomologicalComplexCompIso_hom_app_f, Category.assoc,
      ι_tensorHom_f_assoc, ι_mapCochainTensorXIso_hom]
    dsimp only [Functor.comp_obj, mapHomologicalComplex_obj_X]
    rw [G.ι_mapCochainTensorXIso_hom_assoc, ← G.map_comp_assoc, F.ι_mapCochainTensorXIso_hom,
      G.map_comp_assoc]
    -- `K ⊗ L` is by definition the complex `tensorObj K L`, in which the summands are included.
    have he : G.map (F.map (ιTensorObj K L p q n h')) ≫ e.hom.app ((K ⊗ L).X n) =
        e.hom.app (K.X p ⊗ L.X q) ≫ H.map (ιTensorObj K L p q n h') := e.hom.naturality _
    dsimp only [mapHomologicalComplex_obj_X]
    rw [he, reassoc_of% h]

end Monoidal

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

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃ in
/-- An additive braided monoidal functor that preserves the coproducts in the tensor product of
cochain complexes is braided monoidal on complexes, for the Koszul braidings. -/
instance mapHomologicalComplexBraided {F : C ⥤ D} [F.Additive] [F.Braided]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F] :
    (F.mapHomologicalComplex (.up ℤ)).Braided where
  braided K L := by
    rw [TauCeti.braiding_eq_tensorBraiding, TauCeti.braiding_eq_tensorBraiding,
      mapHomologicalComplex_μ, mapHomologicalComplex_μ, mapCochainTensorIso_hom_tensorBraiding]

end Braided

end

end CategoryTheory.Functor
