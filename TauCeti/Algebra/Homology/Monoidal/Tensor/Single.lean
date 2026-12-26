/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients
import TauCeti.Algebra.Homology.Bifunctor.Single
import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# The tensor product with a complex concentrated in degree zero

Let `K` be a homological complex in a preadditive monoidal category and `M` an object. The tensor
product `K ⊗ M[0]` with the complex concentrated in degree `0` is the complex with terms `Kₙ ⊗ M`
and differentials `d ⊗ M` (`HomologicalComplex.tensorSingleIso`), naturally in `K` and in `M`. So
the statements about tensor products of complexes, such as the Künneth theorem, apply to a complex
with coefficients in `M`.

This is Mathlib's `HomologicalComplex.rightUnitor` with an arbitrary object in place of the
monoidal unit.

On the other side, for a cochain complex `P`, the complex `N ⊗ P` with terms `N ⊗ Pⁿ`
(`HomologicalComplex.tensorCoefficients`) is the tensor product `N[0] ⊗ P`
(`CochainComplex.tensorCoefficientsIsoSingleTensor`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  (K : HomologicalComplex C c) (M : C) [HasTensor K ((single C c 0).obj M)]

/-- The inclusion of the summand `Kₙ ⊗ M[0]₀` into `(K ⊗ M[0])ₙ` is an isomorphism, because the
other summands are zero. -/
instance isIso_ιTensorObj_single (n : I) :
    IsIso (ιTensorObj K ((single C c 0).obj M) n 0 n (add_zero n)) :=
  GradedObject.isIso_ιMapBifunctorMapObj_of_isZero _ _ _ _ (add_zero n)
    fun p q (h : p + q = n) hne ↦ (tensorLeft (K.X p)).map_isZero <|
      isZero_single_obj_X c 0 M q fun hq ↦ hne (by simp_all)

private lemma ιTensorObj_single_d {i j : I} (hij : c.Rel i j) :
    ((K.X i ◁ (singleObjXSelf c 0 M).inv) ≫
        ιTensorObj K ((single C c 0).obj M) i 0 i (add_zero i)) ≫
          (tensorObj K ((single C c 0).obj M)).d i j =
      (K.d i j ▷ M) ≫ (K.X j ◁ (singleObjXSelf c 0 M).inv) ≫
        ιTensorObj K ((single C c 0).obj M) j 0 j (add_zero j) := by
  simp only [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂, mapBifunctor_single_d₂, comp_zero, add_zero]
  rw [mapBifunctor.d₁_eq _ _ _ _ hij _ _ (by simp)]
  dsimp
  simp only [one_smul, whisker_exchange_assoc]

/-- The tensor product `K ⊗ M[0]` with a complex concentrated in degree `0` has the terms `Kₙ ⊗ M`
and the differentials `d ⊗ M`. -/
def tensorSingleIso :
    ((tensorRight M).mapHomologicalComplex c).obj K ≅ tensorObj K ((single C c 0).obj M) :=
  Hom.isoOfComponents
    (fun n ↦
      whiskerLeftIso (K.X n) (singleObjXSelf c 0 M).symm ≪≫
        asIso (ιTensorObj K ((single C c 0).obj M) n 0 n (add_zero n)))
    fun _ _ hij ↦ ιTensorObj_single_d K M hij

/-- In degree `n`, `HomologicalComplex.tensorSingleIso` is the inclusion of the summand
`Kₙ ⊗ M[0]₀`. -/
lemma tensorSingleIso_hom_f (n : I) :
    (tensorSingleIso K M).hom.f n = (K.X n ◁ (singleObjXSelf c 0 M).inv) ≫
      ιTensorObj K ((single C c 0).obj M) n 0 n (add_zero n) :=
  (rfl)

/-- On the summand `Kₙ ⊗ M[0]₀`, the inverse of `HomologicalComplex.tensorSingleIso` is the
identification of `M[0]₀` with `M`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_tensorSingleIso_inv_f (n : I) :
    ιTensorObj K ((single C c 0).obj M) n 0 n (add_zero n) ≫ (tensorSingleIso K M).inv.f n =
      K.X n ◁ (singleObjXSelf c 0 M).hom := by
  have h : ιTensorObj K ((single C c 0).obj M) n 0 n (add_zero n) =
      (K.X n ◁ (singleObjXSelf c 0 M).hom) ≫ (tensorSingleIso K M).hom.f n := by
    rw [tensorSingleIso_hom_f, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp]
  rw [h, Category.assoc]
  exact (congrArg _ (congr_hom (tensorSingleIso K M).hom_inv_id n)).trans (Category.comp_id _)

section Naturality

variable {K M}

/-- `HomologicalComplex.tensorSingleIso` is natural in the complex. -/
@[reassoc]
lemma tensorSingleIso_hom_naturality_left {K' : HomologicalComplex C c}
    [HasTensor K' ((single C c 0).obj M)] (φ : K ⟶ K') :
    (tensorSingleIso K M).hom ≫ tensorHom φ (𝟙 ((single C c 0).obj M)) =
      ((tensorRight M).mapHomologicalComplex c).map φ ≫ (tensorSingleIso K' M).hom := by
  refine hom_ext _ _ fun n ↦ ?_
  have h : (K.X n ◁ (singleObjXSelf c 0 M).inv) ≫
        (φ.f n ⊗ₘ (𝟙 _ : (single C c 0).obj M ⟶ (single C c 0).obj M).f 0) =
      (φ.f n ▷ M) ≫ (K'.X n ◁ (singleObjXSelf c 0 M).inv) := by
    rw [id_f, tensorHom_id, whisker_exchange]
  simp only [comp_f, tensorSingleIso_hom_f, Category.assoc]
  rw [ι_tensorHom]
  -- the component in degree `n` of the image of `φ` is `φ.f n ▷ M` by definition of `tensorRight M`
  exact (reassoc_of% h) _

/-- `HomologicalComplex.tensorSingleIso` is natural in the object. -/
@[reassoc]
lemma tensorSingleIso_hom_naturality_right {M' : C} [HasTensor K ((single C c 0).obj M')]
    (f : M ⟶ M') :
    (tensorSingleIso K M).hom ≫ tensorHom (𝟙 K) ((single C c 0).map f) =
      (NatTrans.mapHomologicalComplex ((tensoringRight C).map f) c).app K ≫
        (tensorSingleIso K M').hom := by
  refine hom_ext _ _ fun n ↦ ?_
  have h : (K.X n ◁ (singleObjXSelf c 0 M).inv) ≫
        ((𝟙 K : K ⟶ K).f n ⊗ₘ ((single C c 0).map f).f 0) =
      (K.X n ◁ f) ≫ (K.X n ◁ (singleObjXSelf c 0 M').inv) := by
    rw [id_f, id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp, single_map_f_self,
      Iso.inv_hom_id_assoc]
  simp only [comp_f, tensorSingleIso_hom_f, Category.assoc]
  rw [ι_tensorHom]
  -- the component in degree `n` of the image of `f` is `K.X n ◁ f` by definition of
  -- `tensoringRight`
  exact (reassoc_of% h) _

end Naturality

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] (P : CochainComplex C ℤ) (N : C)
  [∀ K : CochainComplex C ℤ, HasTensor ((single C (.up ℤ) 0).obj N) K]

/-- The complex `N ⊗ P` is the tensor product of `N`, placed in degree zero, with `P`. -/
def tensorCoefficientsIsoSingleTensor :
    P.tensorCoefficients.obj N ≅ tensorObj ((single C (.up ℤ) 0).obj N) P :=
  (((curriedTensor C).mapBifunctorSingleRowZeroNatIso N).app P).symm

/-- In degree `n`, `tensorCoefficientsIsoSingleTensor` identifies `N` with the term in degree zero
of the single complex and includes the summand of bidegree `(0, n)`. -/
@[simp]
theorem tensorCoefficientsIsoSingleTensor_hom_f (n : ℤ) :
    (P.tensorCoefficientsIsoSingleTensor N).hom.f n =
      (singleObjXSelf (.up ℤ) 0 N).inv ▷ P.X n ≫ ιTensorObj _ P 0 n n (zero_add n) :=
  (curriedTensor C).mapBifunctorSingleRowZeroNatIso_inv_app_f N P n

/-- On the summand of bidegree `(0, n)`, the inverse of `tensorCoefficientsIsoSingleTensor` is the
identification of the term in degree zero of the single complex with `N`. -/
@[reassoc (attr := simp)]
theorem ι_tensorCoefficientsIsoSingleTensor_inv_f (n : ℤ) :
    ιTensorObj ((single C (.up ℤ) 0).obj N) P 0 n n (zero_add n) ≫
        (P.tensorCoefficientsIsoSingleTensor N).inv.f n =
      (singleObjXSelf (.up ℤ) 0 N).hom ▷ P.X n :=
  (curriedTensor C).ι_mapBifunctorSingleRowZeroNatIso_hom_app_f N P n

variable {N} in
/-- `tensorCoefficientsIsoSingleTensor` is natural in the object of coefficients. -/
@[reassoc]
theorem tensorCoefficientsIsoSingleTensor_hom_naturality_left {N' : C}
    [∀ K : CochainComplex C ℤ, HasTensor ((single C (.up ℤ) 0).obj N') K] (f : N ⟶ N') :
    (P.tensorCoefficientsIsoSingleTensor N).hom ≫
        tensorHom ((single C (.up ℤ) 0).map f) (𝟙 P) =
      P.tensorCoefficients.map f ≫ (P.tensorCoefficientsIsoSingleTensor N').hom := by
  refine hom_ext _ _ fun n ↦ ?_
  have h : (singleObjXSelf (.up ℤ) 0 N).inv ▷ P.X n ≫
        (((single C (.up ℤ) 0).map f).f 0 ⊗ₘ (𝟙 P : P ⟶ P).f n) =
      f ▷ P.X n ≫ (singleObjXSelf (.up ℤ) 0 N').inv ▷ P.X n := by
    rw [id_f, tensorHom_id, ← comp_whiskerRight, ← comp_whiskerRight, single_map_f_self,
      Iso.inv_hom_id_assoc]
  rw [comp_f, comp_f, tensorCoefficientsIsoSingleTensor_hom_f,
    tensorCoefficientsIsoSingleTensor_hom_f, tensorCoefficients_map_f]
  -- the term of `N ⊗ P` in degree `n` is `N ⊗ P.X n` by definition (`tensorCoefficients_obj_X`)
  refine (Category.assoc _ _ _).trans ?_
  rw [ι_tensorHom]
  exact (reassoc_of% h) _

variable {P} in
/-- `tensorCoefficientsIsoSingleTensor` is natural in the complex. -/
@[reassoc]
theorem tensorCoefficientsIsoSingleTensor_hom_naturality_right {P' : CochainComplex C ℤ}
    (φ : P ⟶ P') :
    (P.tensorCoefficientsIsoSingleTensor N).hom ≫
        tensorHom (𝟙 ((single C (.up ℤ) 0).obj N)) φ =
      (tensorCoefficientsMap φ).app N ≫ (P'.tensorCoefficientsIsoSingleTensor N).hom := by
  refine hom_ext _ _ fun n ↦ ?_
  have h : (singleObjXSelf (.up ℤ) 0 N).inv ▷ P.X n ≫
        ((𝟙 _ : (single C (.up ℤ) 0).obj N ⟶ (single C (.up ℤ) 0).obj N).f 0 ⊗ₘ φ.f n) =
      N ◁ φ.f n ≫ (singleObjXSelf (.up ℤ) 0 N).inv ▷ P'.X n := by
    rw [id_f, id_tensorHom, whisker_exchange]
  rw [comp_f, comp_f, tensorCoefficientsIsoSingleTensor_hom_f,
    tensorCoefficientsIsoSingleTensor_hom_f, tensorCoefficientsMap_app_f]
  -- the term of `N ⊗ P` in degree `n` is `N ⊗ P.X n` by definition (`tensorCoefficients_obj_X`)
  refine (Category.assoc _ _ _).trans ?_
  rw [ι_tensorHom]
  exact (reassoc_of% h) _

end CochainComplex
