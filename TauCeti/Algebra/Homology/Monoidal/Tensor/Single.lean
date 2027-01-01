/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Bifunctor.Stalk
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map
import TauCeti.Algebra.Homology.Bifunctor.Single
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

For cochain complexes `A[0]` and `B[0]` which are both concentrated in degree `0`, the isomorphism
`A[0] ⊗ B[0] ≅ (A ⊗ B)[0]` is `CategoryTheory.Functor.mapBifunctorSingleIso` for the tensor product
of `C`. This file proves that it is compatible with the unitors
(`HomologicalComplex.mapBifunctorSingleIso_hom_comp_leftUnitor`,
`HomologicalComplex.mapBifunctorSingleIso_hom_comp_rightUnitor`), with the associators
(`HomologicalComplex.mapBifunctorSingleIso_hom_comp_associator`) and with monoidal functors
(`CategoryTheory.Functor.tensorHom_comp_mapCochainTensorIso_hom_comp_mapBifunctorSingleIso`).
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

/-- In degree `i + j`, the inverse of `A[i] ⊗ B[j] ≅ (A ⊗ B)[i + j]` is the inclusion of the only
nonzero summand, up to the identifications of the terms. -/
lemma mapBifunctorSingleIso_inv_f_eq_tensorHom (A B : C) (i j : ℤ) :
    ((curriedTensor C).mapBifunctorSingleIso A B i j).inv.f (i + j) =
      (singleObjXSelf (.up ℤ) (i + j) (A ⊗ B)).hom ≫
        ((singleObjXSelf (.up ℤ) i A).inv ⊗ₘ (singleObjXSelf (.up ℤ) j B).inv) ≫
        ιTensorObj ((single C (.up ℤ) i).obj A) ((single C (.up ℤ) j).obj B) i j (i + j) rfl := by
  rw [tensorHom_def', Category.assoc]
  exact (curriedTensor C).mapBifunctorSingleIso_inv_f A B i j

/-- On the only nonzero summand, `A[i] ⊗ B[j] ≅ (A ⊗ B)[i + j]` is the tensor product of the
identifications of the terms. -/
@[reassoc]
lemma ιTensorObj_mapBifunctorSingleIso_hom_f (A B : C) (i j : ℤ) :
    ιTensorObj ((single C (.up ℤ) i).obj A) ((single C (.up ℤ) j).obj B) i j (i + j) rfl ≫
        ((curriedTensor C).mapBifunctorSingleIso A B i j).hom.f (i + j) =
      ((singleObjXSelf (.up ℤ) i A).hom ⊗ₘ (singleObjXSelf (.up ℤ) j B).hom) ≫
        (singleObjXSelf (.up ℤ) (i + j) (A ⊗ B)).inv := by
  rw [tensorHom_def, Category.assoc]
  exact (curriedTensor C).ι_mapBifunctorSingleIso_hom_f A B i j

section SingleSingle

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- The comparison `𝟙[0] ⊗ B[0] ≅ (𝟙 ⊗ B)[0]` is compatible with the left unitors. -/
@[reassoc]
lemma mapBifunctorSingleIso_hom_comp_leftUnitor (B : C) :
    ((curriedTensor C).mapBifunctorSingleIso (𝟙_ C) B 0 0).hom ≫
        (single C (.up ℤ) 0).map (λ_ B).hom =
      (λ_ ((single C (.up ℤ) 0).obj B)).hom := by
  refine (((curriedTensor C).mapBifunctorSingleIso (𝟙_ C) B 0 0).inv_comp_eq.1 ?_).symm
  apply from_single_hom_ext
  -- The lemma is about the component in degree `0 + 0`, which reduces to `0`, so it is applied as a
  -- term.
  refine (congrArg (· ≫ _) ((curriedTensor C).mapBifunctorSingleIso_inv_f (𝟙_ C) B 0 0)).trans ?_
  dsimp only [curriedTensor_obj_map, curriedTensor_map_app, curriedTensor_obj_obj]
  rw [Category.assoc, Category.assoc, Category.assoc]
  -- `𝟙_ (HomologicalComplex C c)` is by definition the single complex on `𝟙_ C`.
  refine (congrArg (fun u ↦ _ ≫ _ ≫ _ ≫ u) (ι_leftUnitor_hom_f _ 0)).trans ?_
  rw [inv_hom_whiskerRight_assoc, leftUnitor_naturality]
  exact (single_map_f_self (.up ℤ) 0 (λ_ B).hom).symm

/-- The comparison `A[0] ⊗ 𝟙[0] ≅ (A ⊗ 𝟙)[0]` is compatible with the right unitors. -/
@[reassoc]
lemma mapBifunctorSingleIso_hom_comp_rightUnitor (A : C) :
    ((curriedTensor C).mapBifunctorSingleIso A (𝟙_ C) 0 0).hom ≫
        (single C (.up ℤ) 0).map (ρ_ A).hom =
      (ρ_ ((single C (.up ℤ) 0).obj A)).hom := by
  refine (((curriedTensor C).mapBifunctorSingleIso A (𝟙_ C) 0 0).inv_comp_eq.1 ?_).symm
  apply from_single_hom_ext
  -- The lemma is about the component in degree `0 + 0`, which reduces to `0`, so it is applied as a
  -- term.
  refine (congrArg (· ≫ _) ((curriedTensor C).mapBifunctorSingleIso_inv_f A (𝟙_ C) 0 0)).trans ?_
  dsimp only [curriedTensor_obj_map, curriedTensor_map_app, curriedTensor_obj_obj]
  rw [Category.assoc, Category.assoc, Category.assoc, whisker_exchange_assoc]
  -- `𝟙_ (HomologicalComplex C c)` is by definition the single complex on `𝟙_ C`.
  refine (congrArg (fun u ↦ _ ≫ _ ≫ _ ≫ u) (ι_rightUnitor_hom_f _ 0)).trans ?_
  rw [whiskerLeft_inv_hom_assoc, rightUnitor_naturality]
  exact (single_map_f_self (.up ℤ) 0 (ρ_ A).hom).symm

/-- The comparison `A[0] ⊗ B[0] ≅ (A ⊗ B)[0]` is compatible with the associators. -/
@[reassoc]
lemma mapBifunctorSingleIso_hom_comp_associator
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] (A B D : C) :
    (((curriedTensor C).mapBifunctorSingleIso A B 0 0).hom ▷ (single C (.up ℤ) 0).obj D) ≫
        ((curriedTensor C).mapBifunctorSingleIso (A ⊗ B) D 0 0).hom ≫
        (single C (.up ℤ) 0).map (α_ A B D).hom =
      (α_ ((single C (.up ℤ) 0).obj A) ((single C (.up ℤ) 0).obj B)
          ((single C (.up ℤ) 0).obj D)).hom ≫
        ((single C (.up ℤ) 0).obj A ◁ ((curriedTensor C).mapBifunctorSingleIso B D 0 0).hom) ≫
        ((curriedTensor C).mapBifunctorSingleIso A (B ⊗ D) 0 0).hom := by
  let K (M : C) := (single C (.up ℤ) 0).obj M
  let e (M : C) := singleObjXSelf (.up ℤ) 0 M
  -- The general isomorphism has target `(M ⊗ N)[0 + 0]`, and `0 + 0` reduces to `0`. The types
  -- given to `s`, `hinv` and `hι` replace `0 + 0` by `0`, so that the later steps can
  -- rewrite with them.
  let s (M N : C) : K M ⊗ K N ≅ K (M ⊗ N) := (curriedTensor C).mapBifunctorSingleIso M N 0 0
  have hinv (M N : C) : (s M N).inv.f 0 =
      (e (M ⊗ N)).hom ≫ ((e M).inv ⊗ₘ (e N).inv) ≫ ιTensorObj (K M) (K N) 0 0 0 rfl :=
    mapBifunctorSingleIso_inv_f_eq_tensorHom M N 0 0
  have hι (M N : C) : ιTensorObj (K M) (K N) 0 0 0 rfl ≫ (s M N).hom.f 0 =
      ((e M).hom ⊗ₘ (e N).hom) ≫ (e (M ⊗ N)).inv :=
    ιTensorObj_mapBifunctorSingleIso_hom_f M N 0 0
  -- All complexes are concentrated in degree `0`, where the claim is naturality of the associator
  -- of `C` for the identifications `e`.
  have hα := ι_ι_associator_hom (K A) (K B) (K D) 0 0 0 0 0 0 rfl rfl rfl rfl
  have h₁ : (s (A ⊗ B) D).inv.f 0 ≫ ((s A B).inv ▷ K D).f 0 =
      (e ((A ⊗ B) ⊗ D)).hom ≫ (((e A).inv ⊗ₘ (e B).inv) ⊗ₘ (e D).inv) ≫
        (ιTensorObj (K A) (K B) 0 0 0 rfl ▷ (K D).X 0) ≫
          ιTensorObj (K A ⊗ K B) (K D) 0 0 0 rfl := by
    rw [hinv, Category.assoc, Category.assoc, ι_whiskerRight, hinv]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
  have h₂ : (K A).X 0 ◁ ιTensorObj (K B) (K D) 0 0 0 rfl ≫
      ιTensorObj (K A) (K B ⊗ K D) 0 0 0 rfl ≫ (K A ◁ (s B D).hom).f 0 ≫
        (s A (B ⊗ D)).hom.f 0 =
      ((e A).hom ⊗ₘ ((e B).hom ⊗ₘ (e D).hom)) ≫ (e (A ⊗ B ⊗ D)).inv := by
    rw [ι_whiskerLeft_assoc, hι, ← whiskerLeft_comp_assoc, hι]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  have h : (single C (.up ℤ) 0).map (α_ A B D).hom =
      (s (A ⊗ B) D).inv ≫ ((s A B).inv ▷ K D) ≫ (α_ (K A) (K B) (K D)).hom ≫
        (K A ◁ (s B D).hom) ≫ (s A (B ⊗ D)).hom := by
    apply from_single_hom_ext
    simp only [comp_f]
    rw [reassoc_of% h₁, reassoc_of% hα, h₂, associator_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    simp [single_map_f_self, e]
  exact (Category.assoc _ _ _).symm.trans
    ((Iso.eq_inv_comp (whiskerRightIso (s A B) (K D) ≪≫ s (A ⊗ B) D)).1
      (h.trans (Category.assoc _ _ _).symm))

end SingleSingle

end HomologicalComplex

namespace CategoryTheory.Functor

open HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [HasZeroObject C] [HasZeroObject D]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ : GradedObject ℤ D, GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X₂)]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [∀ X Y, IsIso (LaxMonoidal.μ F X Y)]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]

/-- The cochain tensor comparison `F K ⊗ F L ≅ F (K ⊗ L)`, on complexes concentrated in the degrees
`i` and `j`, is the tensorator of `F` placed in degree `i + j`. -/
@[reassoc]
lemma tensorHom_comp_mapCochainTensorIso_hom_comp_mapBifunctorSingleIso (A B : C) (i j : ℤ) :
    ((singleMapHomologicalComplex F (.up ℤ) i).inv.app A ⊗ₘ
          (singleMapHomologicalComplex F (.up ℤ) j).inv.app B) ≫
        (F.mapCochainTensorIso ((single C (.up ℤ) i).obj A) ((single C (.up ℤ) j).obj B)).hom ≫
        (F.mapHomologicalComplex (.up ℤ)).map
          ((curriedTensor C).mapBifunctorSingleIso A B i j).hom =
      ((curriedTensor D).mapBifunctorSingleIso (F.obj A) (F.obj B) i j).hom ≫
        (single D (.up ℤ) (i + j)).map (LaxMonoidal.μ F A B) ≫
        (singleMapHomologicalComplex F (.up ℤ) (i + j)).inv.app (A ⊗ B) := by
  rw [← Iso.inv_comp_eq]
  apply from_single_hom_ext
  dsimp only [Functor.comp_obj, curriedTensor_obj_obj]
  simp only [comp_f, mapBifunctorSingleIso_inv_f_eq_tensorHom, Category.assoc, ι_tensorHom_f_assoc,
    mapHomologicalComplex_map_f, mapCochainTensorIso_hom_f, ι_mapCochainTensorXIso_hom_assoc,
    singleMapHomologicalComplex_inv_app_self, single_map_f_self, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc]
  rw [← F.map_comp, ιTensorObj_mapBifunctorSingleIso_hom_f, F.map_comp,
    LaxMonoidal.μ_natural_assoc, ← F.map_comp_assoc, tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, F.map_id, Category.id_comp]

end CategoryTheory.Functor
