/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# Pulling back the grading of a tensor product of graded objects

Let `e : I ≃+ J` be an isomorphism of additive monoids. Pulling back the grading of graded
objects, `X ↦ X ∘ e`, commutes with Mathlib's tensor product of graded objects
(`CategoryTheory.GradedObject.Monoidal.comapTensorObjIso`): the summand `X (e i) ⊗ Y (e j)` of
the pulled back tensor product in degree `i + j` is the summand of bidegree `(e i, e j)` of
`X ⊗ Y` in degree `e (i + j)`, and `e` is a bijection between the index sets of these
coproducts. It also preserves the unit
(`CategoryTheory.GradedObject.Monoidal.comapTensorUnitIso`), compatibly with the unitors
(`CategoryTheory.GradedObject.Monoidal.comap_leftUnitor_hom`,
`CategoryTheory.GradedObject.Monoidal.comap_rightUnitor_hom`). These comparisons are the tensorator
and unit comparison of pulling back the grading as a monoidal functor, also for cocycle-twisted
graded objects (`TauCeti.TwistedGradedObject.comapMonoidal`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Category

namespace CategoryTheory.GradedObject.Monoidal

variable {I J C : Type*} [AddMonoid I] [AddMonoid J] [Category* C] [MonoidalCategory C]

variable (e : I ≃+ J)

section Tensor

variable (X Y : GradedObject J C) [HasTensor X Y]
  [HasTensor ((comap C e).obj X) ((comap C e).obj Y)]

/-- The tensor product of two graded objects commutes with pulling back the grading along an
additive isomorphism: the summand `X (e i) ⊗ Y (e j)` of the pulled back tensor product in degree
`i + j` is the summand of bidegree `(e i, e j)` of `X ⊗ Y` in degree `e (i + j)`. -/
def comapTensorObjIso :
    tensorObj ((comap C e).obj X) ((comap C e).obj Y) ≅ (comap C e).obj (tensorObj X Y) where
  hom n := tensorObjDesc (X₁ := (comap C e).obj X) (X₂ := (comap C e).obj Y) fun i j h ↦
    ιTensorObj X Y (e i) (e j) (e n) (by rw [← h, map_add])
  inv n := tensorObjDesc (X₁ := X) (X₂ := Y) fun a b h ↦
    eqToHom (by simp) ≫ ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) (e.symm a)
      (e.symm b) n (by rw [← map_add, h, AddEquiv.symm_apply_apply])
  hom_inv_id := by
    ext n : 1
    refine tensorObj_ext _ _ fun i j h ↦ ?_
    simp only [categoryOfGradedObjects_comp, ι_tensorObjDesc_assoc, ι_tensorObjDesc,
      categoryOfGradedObjects_id, comp_id]
    exact eqToHom_comp_ιTensorObj _ _ (e.symm_apply_apply i).symm (e.symm_apply_apply j).symm
      _ _ _
  inv_hom_id := by
    ext n : 1
    refine tensorObj_ext _ _ fun a b h ↦ ?_
    simp only [categoryOfGradedObjects_comp, ι_tensorObjDesc_assoc, ι_tensorObjDesc,
      categoryOfGradedObjects_id, assoc]
    refine (eqToHom_comp_ιTensorObj X Y (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm
      _ _ _).trans (comp_id _).symm

/-- The comparison `comapTensorObjIso` on the summand of bidegree `(i, j)`. -/
@[reassoc (attr := simp)]
lemma ι_comapTensorObjIso_hom (i j n : I) (h : i + j = n) :
    ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) i j n h ≫
        (comapTensorObjIso e X Y).hom n =
      ιTensorObj X Y (e i) (e j) (e n) (by rw [← h, map_add]) :=
  by simp [comapTensorObjIso]

/-- The inverse comparison `comapTensorObjIso` on the summand of bidegree `(a, b)`: it is the
summand of bidegree `(e⁻¹ a, e⁻¹ b)` of the pulled back tensor product. -/
@[reassoc (attr := simp)]
lemma ι_comapTensorObjIso_inv (a b : J) (n : I) (h : a + b = e n) :
    ιTensorObj X Y a b (e n) h ≫ (comapTensorObjIso e X Y).inv n =
      eqToHom (by simp) ≫ ιTensorObj ((comap C e).obj X) ((comap C e).obj Y) (e.symm a)
        (e.symm b) n (by rw [← map_add, h, AddEquiv.symm_apply_apply]) :=
  by simp [comapTensorObjIso]

end Tensor

section Triple

variable (X Y Z : GradedObject J C)

/-- On the summand `(X (e i) ⊗ Y (e j)) ⊗ Z (e k)`, the two comparisons `comapTensorObjIso`
from the pulled back left-associated triple tensor product are the inclusion of that summand in
`(X ⊗ Y) ⊗ Z`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj₃'_comapTensorObjIso_hom [HasTensor X Y] [HasTensor (tensorObj X Y) Z]
    [HasTensor ((comap C e).obj X) ((comap C e).obj Y)]
    [HasTensor (tensorObj ((comap C e).obj X) ((comap C e).obj Y)) ((comap C e).obj Z)]
    [HasTensor ((comap C e).obj (tensorObj X Y)) ((comap C e).obj Z)]
    (i j k n : I) (h : i + j + k = n) :
    ιTensorObj₃' ((comap C e).obj X) ((comap C e).obj Y) ((comap C e).obj Z) i j k n h ≫
        tensorHom (comapTensorObjIso e X Y).hom (𝟙 ((comap C e).obj Z)) n ≫
          (comapTensorObjIso e (tensorObj X Y) Z).hom n =
      ιTensorObj₃' X Y Z (e i) (e j) (e k) (e n) (by rw [← h, map_add, map_add]) := by
  -- Fix the intermediate degree `e (i + j)` of the right-hand side.
  rw [ιTensorObj₃'_eq X Y Z _ _ _ _ _ (e (i + j)) (map_add e i j).symm]
  simp [ιTensorObj₃', ← comp_whiskerRight_assoc]

/-- On the summand `X (e i) ⊗ Y (e j) ⊗ Z (e k)`, the two comparisons `comapTensorObjIso`
from the pulled back right-associated triple tensor product are the inclusion of that summand in
`X ⊗ (Y ⊗ Z)`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj₃_comapTensorObjIso_hom [HasTensor Y Z] [HasTensor X (tensorObj Y Z)]
    [HasTensor ((comap C e).obj Y) ((comap C e).obj Z)]
    [HasTensor ((comap C e).obj X) (tensorObj ((comap C e).obj Y) ((comap C e).obj Z))]
    [HasTensor ((comap C e).obj X) ((comap C e).obj (tensorObj Y Z))]
    (i j k n : I) (h : i + j + k = n) :
    ιTensorObj₃ ((comap C e).obj X) ((comap C e).obj Y) ((comap C e).obj Z) i j k n h ≫
        tensorHom (𝟙 ((comap C e).obj X)) (comapTensorObjIso e Y Z).hom n ≫
          (comapTensorObjIso e X (tensorObj Y Z)).hom n =
      ιTensorObj₃ X Y Z (e i) (e j) (e k) (e n) (by rw [← h, map_add, map_add]) := by
  -- Fix the intermediate degrees `e (j + k)` and `j + k` of both sides.
  rw [ιTensorObj₃_eq X Y Z _ _ _ _ _ (e (j + k)) (map_add e j k).symm,
    ιTensorObj₃_eq _ _ _ _ _ _ _ _ (j + k) rfl]
  simp [← whiskerLeft_comp_assoc]

end Triple

section Unit

variable [DecidableEq I] [DecidableEq J] [HasInitial C]

/-- The unit graded object is preserved by pulling back the grading along an additive
isomorphism: in each degree `n`, both sides are `𝟙_ C` when `n = 0` and initial otherwise. -/
def comapTensorUnitIso : (tensorUnit : GradedObject I C) ≅ (comap C e).obj tensorUnit :=
  GradedObject.isoMk _ _ fun n ↦ eqToIso (by simp [tensorUnit, single])

/-- In each degree, the comparison `comapTensorUnitIso` is an identification of objects. -/
@[simp]
lemma comapTensorUnitIso_hom_apply (n : I) :
    (comapTensorUnitIso (C := C) e).hom n = eqToHom (by simp [tensorUnit, single]) :=
  (rfl)

/-- In each degree, the inverse comparison `comapTensorUnitIso` is an identification of objects. -/
@[simp]
lemma comapTensorUnitIso_inv_apply (n : I) :
    (comapTensorUnitIso (C := C) e).inv n = eqToHom (by simp [tensorUnit, single]) :=
  (rfl)

/-- Pulling back the grading along an additive isomorphism is compatible with the left unitors,
through the comparisons `comapTensorUnitIso` and `comapTensorObjIso`. -/
lemma comap_leftUnitor_hom
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    (X : GradedObject J C) [HasTensor ((comap C e).obj tensorUnit) ((comap C e).obj X)] :
    (leftUnitor ((comap C e).obj X)).hom =
      tensorHom (comapTensorUnitIso e).hom (𝟙 _) ≫ (comapTensorObjIso e tensorUnit X).hom ≫
        (comap C e).map (leftUnitor X).hom := by
  ext n : 1
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = n := by simpa using h
    simp only [categoryOfGradedObjects_comp, ι_tensorHom_assoc, comapTensorUnitIso_hom_apply,
      categoryOfGradedObjects_id, tensorHom_id, eqToHom_whiskerRight,
      ι_comapTensorObjIso_hom_assoc, Pi.comap_map, ιTensorObj_leftUnitor_hom]
    -- The pulled back unit in degree `0` is the unit in degree `e 0 = 0`.
    rw [← eqToHom_comp_ιTensorObj _ X (map_zero e) rfl (by rw [map_zero]) _ (zero_add (e j)),
      assoc, eqToHom_trans_assoc, ιTensorObj_leftUnitor_hom]
    -- The unit identifications `tensorUnit₀` of both gradings agree.
    rw [← eqToHom_comp_tensorUnit₀_hom (K := J) (by simp [tensorUnit, single]), comp_whiskerRight,
      eqToHom_whiskerRight, assoc]
    -- The pulled back object `(comap C e).obj X` is `X ∘ e` by definition.
    rfl
  · exact ((isInitialTensorUnitApply i hi).isInitialObj
      ((curriedTensor C).flip.obj (X (e j)))).hom_ext _ _

/-- Pulling back the grading along an additive isomorphism is compatible with the right unitors,
through the comparisons `comapTensorUnitIso` and `comapTensorObjIso`. -/
lemma comap_rightUnitor_hom
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    (X : GradedObject J C) [HasTensor ((comap C e).obj X) ((comap C e).obj tensorUnit)] :
    (rightUnitor ((comap C e).obj X)).hom =
      tensorHom (𝟙 _) (comapTensorUnitIso e).hom ≫ (comapTensorObjIso e X tensorUnit).hom ≫
        (comap C e).map (rightUnitor X).hom := by
  ext n : 1
  refine tensorObj_ext _ _ fun i j h ↦ ?_
  by_cases hj : j = 0
  · subst hj
    obtain rfl : i = n := by simpa using h
    simp only [categoryOfGradedObjects_comp, ι_tensorHom_assoc, comapTensorUnitIso_hom_apply,
      categoryOfGradedObjects_id, id_tensorHom, whiskerLeft_eqToHom,
      ι_comapTensorObjIso_hom_assoc, Pi.comap_map, ιTensorObj_rightUnitor_hom]
    -- The pulled back unit in degree `0` is the unit in degree `e 0 = 0`.
    rw [← eqToHom_comp_ιTensorObj X _ rfl (map_zero e) (by rw [map_zero]) _ (add_zero (e i)),
      assoc, eqToHom_trans_assoc, ιTensorObj_rightUnitor_hom]
    -- The unit identifications `tensorUnit₀` of both gradings agree.
    rw [← eqToHom_comp_tensorUnit₀_hom (K := J) (by simp [tensorUnit, single]), whiskerLeft_comp,
      whiskerLeft_eqToHom, assoc]
    -- The pulled back object `(comap C e).obj X` is `X ∘ e` by definition.
    rfl
  · exact ((isInitialTensorUnitApply j hj).isInitialObj
      ((curriedTensor C).obj (X (e i)))).hom_ext _ _

end Unit

end CategoryTheory.GradedObject.Monoidal
