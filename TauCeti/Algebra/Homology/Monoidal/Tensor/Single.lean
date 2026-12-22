/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Homology.Bifunctor.Single
import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# The tensor product with a complex concentrated in degree zero

Let `K` be a homological complex in a preadditive monoidal category and `M` an object. The tensor
product `K ⊗ M[0]` with the complex concentrated in degree `0` is the complex with terms `Kₙ ⊗ M`
and differentials `d ⊗ M` (`HomologicalComplex.tensorSingleIso`). So the statements about tensor
products of complexes, such as the Künneth theorem, apply to a complex with coefficients in `M`.

This is Mathlib's `HomologicalComplex.rightUnitor` with an arbitrary object in place of the
monoidal unit.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  (K : HomologicalComplex C c) (M : C) [HasTensor K ((single C c 0).obj M)]

private lemma isIso_ιTensorObj_single (n : I) :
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
      haveI := isIso_ιTensorObj_single K M n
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

end HomologicalComplex
