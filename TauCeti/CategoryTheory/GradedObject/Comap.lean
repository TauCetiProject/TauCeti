/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GradedObject.Monoidal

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

To compare unitors on summands, this file also records how the unitors of graded objects act on
the summands of degree `(0, j)` and `(j, 0)`
(`CategoryTheory.GradedObject.Monoidal.ιTensorObj_leftUnitor_hom`,
`CategoryTheory.GradedObject.Monoidal.ιTensorObj_rightUnitor_hom`), and that the inclusions of
summands with equal bidegrees agree
(`CategoryTheory.GradedObject.Monoidal.eqToHom_comp_ιTensorObj`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Category

namespace CategoryTheory.GradedObject.Monoidal

variable {I J C : Type*} [AddMonoid I] [AddMonoid J] [Category* C] [MonoidalCategory C]

/-- The inclusions of the summands of bidegrees `(i, j)` and `(i', j')` of a tensor product of
graded objects agree when `i = i'` and `j = j'`, up to the identification of the summands. -/
@[reassoc]
lemma eqToHom_comp_ιTensorObj (X Y : GradedObject I C) [HasTensor X Y] {i i' j j' : I}
    (hi : i = i') (hj : j = j') (h : X i ⊗ Y j = X i' ⊗ Y j') (n : I) (h' : i' + j' = n) :
    eqToHom h ≫ ιTensorObj X Y i' j' n h' = ιTensorObj X Y i j n (by rw [hi, hj, h']) := by
  subst hi hj
  simp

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
  rw [ιTensorObj₃'_eq X Y Z _ _ _ _ _ (e (i + j)) (map_add e i j).symm, ιTensorObj₃', assoc,
    ι_tensorHom_assoc, ι_comapTensorObjIso_hom, categoryOfGradedObjects_id, tensorHom_id,
    ← comp_whiskerRight_assoc, ι_comapTensorObjIso_hom]
  -- The pulled back object `(comap C e).obj Z` is `Z ∘ e` by definition.
  rfl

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
  rw [ιTensorObj₃_eq X Y Z _ _ _ _ _ (e (j + k)) (map_add e j k).symm,
    ιTensorObj₃_eq _ _ _ _ _ _ _ _ (j + k) rfl, assoc, ι_tensorHom_assoc,
    ι_comapTensorObjIso_hom, categoryOfGradedObjects_id, id_tensorHom,
    ← whiskerLeft_comp_assoc, ι_comapTensorObjIso_hom]
  -- The pulled back object `(comap C e).obj X` is `X ∘ e` by definition.
  rfl

end Triple

section Unit

variable [DecidableEq I] [DecidableEq J] [HasInitial C]

/-- The unit graded object is preserved by pulling back the grading along an additive
isomorphism: in each degree `n`, both sides are `𝟙_ C` when `n = 0` and initial otherwise. -/
def comapTensorUnitIso : (tensorUnit : GradedObject I C) ≅ (comap C e).obj tensorUnit :=
  GradedObject.isoMk _ _ fun n ↦ eqToIso (by simp [tensorUnit, single])

/-- In each degree, the comparison `comapTensorUnitIso` is an identification of objects. -/
lemma comapTensorUnitIso_hom_apply (n : I) :
    (comapTensorUnitIso (C := C) e).hom n = eqToHom (by simp [tensorUnit, single]) :=
  (rfl)

/-- In each degree, the inverse comparison `comapTensorUnitIso` is an identification of objects. -/
lemma comapTensorUnitIso_inv_apply (n : I) :
    (comapTensorUnitIso (C := C) e).inv n = eqToHom (by simp [tensorUnit, single]) :=
  (rfl)

/-- The left unitor of graded objects on the summand `tensorUnit 0 ⊗ X j` of degree `j`. -/
@[reassoc]
lemma ιTensorObj_leftUnitor_hom
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    (X : GradedObject I C) (j : I) :
    ιTensorObj tensorUnit X 0 j j (zero_add j) ≫ (leftUnitor X).hom j =
      tensorUnit₀.hom ▷ X j ≫ (λ_ (X j)).hom := by
  rw [← cancel_mono ((leftUnitor X).inv j), assoc, Iso.hom_inv_id_eval, comp_id,
    leftUnitor_inv_apply]
  simp [← comp_whiskerRight_assoc]

/-- The right unitor of graded objects on the summand `X j ⊗ tensorUnit 0` of degree `j`. -/
@[reassoc]
lemma ιTensorObj_rightUnitor_hom
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    (X : GradedObject I C) (j : I) :
    ιTensorObj X tensorUnit j 0 j (add_zero j) ≫ (rightUnitor X).hom j =
      X j ◁ tensorUnit₀.hom ≫ (ρ_ (X j)).hom := by
  rw [← cancel_mono ((rightUnitor X).inv j), assoc, Iso.hom_inv_id_eval, comp_id,
    rightUnitor_inv_apply]
  simp [← whiskerLeft_comp_assoc]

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
    rw [← assoc]
    congr 1
    -- Both unit identifications `tensorUnit₀` are identifications of objects.
    have key {P Q S : C} (p : P = S) (q : P ⊗ X (e j) = Q ⊗ X (e j)) (r : Q = S) :
        eqToHom p ▷ X (e j) = eqToHom q ≫ eqToHom r ▷ X (e j) := by
      cases r; cases p; simp
    refine key ?_ ?_ ?_ <;> simp [Monoidal.tensorUnit, single]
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
    rw [← assoc]
    congr 1
    -- Both unit identifications `tensorUnit₀` are identifications of objects.
    have key {P Q S : C} (p : P = S) (q : X (e i) ⊗ P = X (e i) ⊗ Q) (r : Q = S) :
        X (e i) ◁ eqToHom p = eqToHom q ≫ X (e i) ◁ eqToHom r := by
      cases r; cases p; simp
    refine key ?_ ?_ ?_ <;> simp [Monoidal.tensorUnit, single]
  · exact ((isInitialTensorUnitApply j hj).isInitialObj
      ((curriedTensor C).obj (X (e i)))).hom_ext _ _

end Unit

end CategoryTheory.GradedObject.Monoidal
