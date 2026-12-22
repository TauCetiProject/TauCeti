/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Degree-dependent scalars on graded tensor products

`CategoryTheory.GradedObject.Monoidal.scaleTensorObj` multiplies the summand of bidegree
`(i, j)` by a prescribed scalar. Unit-valued scalars give an automorphism
`scaleTensorIso`. These maps provide tensorators for changes of cocycle in graded categories.
The construction uses Mathlib's `tensorObjDesc` and its coproduct inclusions.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.GradedObject.Monoidal

variable {I R C : Type*} [AddMonoid I] [Semiring R] [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear R C]

section Binary

variable (X Y : GradedObject I C) [HasTensor X Y]

/-- Multiply the summand of bidegree `(i, j)` by `u i j`. -/
def scaleTensorObj (u : I → I → R) : tensorObj X Y ⟶ tensorObj X Y := fun n ↦
  tensorObjDesc fun i j h ↦ u i j • ιTensorObj X Y i j n h

/-- The action of a degree-dependent scalar on a tensor summand. -/
@[reassoc (attr := simp)]
lemma ι_scaleTensorObj (u : I → I → R) (i j n : I) (h : i + j = n) :
    ιTensorObj X Y i j n h ≫ scaleTensorObj X Y u n =
      u i j • ιTensorObj X Y i j n h := by
  simp [scaleTensorObj]

/-- The constant scalar one acts as the identity. -/
@[simp]
lemma scaleTensorObj_one : scaleTensorObj X Y (fun _ _ ↦ (1 : R)) = 𝟙 _ := by
  ext n i j h
  simp

/-- Composition multiplies the scalar functions. -/
@[reassoc]
lemma scaleTensorObj_comp (u v : I → I → R) :
    scaleTensorObj X Y u ≫ scaleTensorObj X Y v =
      scaleTensorObj X Y (fun i j ↦ u i j * v i j) := by
  ext n i j h
  simp [smul_smul]

variable {X Y}

/-- Degree-dependent scalars commute with maps of graded tensor products. -/
@[reassoc]
lemma tensorHom_scaleTensorObj {X' Y' : GradedObject I C} [HasTensor X' Y']
    (f : X ⟶ X') (g : Y ⟶ Y') (u : I → I → R) :
    tensorHom f g ≫ scaleTensorObj X' Y' u =
      scaleTensorObj X Y u ≫ tensorHom f g := by
  ext n i j h
  simp

variable (X Y)

/-- Unit-valued degree-dependent scalars give an automorphism of a graded tensor product. -/
def scaleTensorIso (u : I → I → Rˣ) : tensorObj X Y ≅ tensorObj X Y where
  hom := scaleTensorObj X Y fun i j ↦ (u i j : R)
  inv := scaleTensorObj X Y fun i j ↦ (((u i j)⁻¹ : Rˣ) : R)
  hom_inv_id := by rw [scaleTensorObj_comp]; simp
  inv_hom_id := by rw [scaleTensorObj_comp]; simp

/-- The forward map of `scaleTensorIso`. -/
@[simp]
lemma scaleTensorIso_hom (u : I → I → Rˣ) :
    (scaleTensorIso X Y u).hom = scaleTensorObj X Y fun i j ↦ (u i j : R) := (rfl)

/-- The inverse map of `scaleTensorIso`. -/
@[simp]
lemma scaleTensorIso_inv (u : I → I → Rˣ) :
    (scaleTensorIso X Y u).inv = scaleTensorObj X Y fun i j ↦ (((u i j)⁻¹ : Rˣ) : R) := (rfl)

variable {S : Type*} [CommSemiring S] [Linear S C] [MonoidalPreadditive C]
  [MonoidalLinear S C] in
/-- Degreewise scalar maps compare two tensor scalings whenever their scalars satisfy
`u i j * t (i + j) = t i * t j * v i j`. This is the tensor compatibility equation for a
scalar natural transformation. -/
lemma scaleTensorObj_comp_smul_id (u v : I → I → S) (t : I → S)
    (h : ∀ i j, u i j * t (i + j) = t i * t j * v i j) :
    scaleTensorObj X Y u ≫ (fun n ↦ t n • 𝟙 (tensorObj X Y n)) =
      tensorHom (fun i ↦ t i • 𝟙 (X i)) (fun j ↦ t j • 𝟙 (Y j)) ≫
        scaleTensorObj X Y v := by
  ext n i j hij
  simp only [categoryOfGradedObjects_comp]
  rw [ι_scaleTensorObj_assoc, ι_tensorHom_assoc]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    ι_scaleTensorObj, smul_smul, ← hij]
  congr 1
  calc
    _ = u i j * t (i + j) := mul_comm _ _
    _ = t i * t j * v i j := h i j
    _ = _ := by ac_rfl

end Binary

section Triple

/-- A scalar on the outer left-associated tensor product acts in bidegree `(i + j, k)`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj₃'_scaleTensorObj (X Y Z : GradedObject I C)
    [HasTensor X Y] [HasTensor (tensorObj X Y) Z]
    (u : I → I → R) (i j k n : I) (h : i + j + k = n) :
    ιTensorObj₃' X Y Z i j k n h ≫ scaleTensorObj (tensorObj X Y) Z u n =
      u (i + j) k • ιTensorObj₃' X Y Z i j k n h := by
  simp [ιTensorObj₃', Linear.comp_smul]

/-- A scalar on the outer right-associated tensor product acts in bidegree `(i, j + k)`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj₃_scaleTensorObj (X Y Z : GradedObject I C)
    [HasTensor Y Z] [HasTensor X (tensorObj Y Z)]
    (u : I → I → R) (i j k n : I) (h : i + j + k = n) :
    ιTensorObj₃ X Y Z i j k n h ≫ scaleTensorObj X (tensorObj Y Z) u n =
      u i (j + k) • ιTensorObj₃ X Y Z i j k n h := by
  simp [ιTensorObj₃, Linear.comp_smul]

variable [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Scaling the first two factors of a homogeneous triple acts in bidegree `(i, j)`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj₃'_tensorHom_scaleTensorObj (X Y Z : GradedObject I C)
    [HasTensor X Y] [HasTensor (tensorObj X Y) Z]
    (u : I → I → R) (i j k n : I) (h : i + j + k = n) :
    ιTensorObj₃' X Y Z i j k n h ≫ tensorHom (scaleTensorObj X Y u) (𝟙 Z) n =
      u i j • ιTensorObj₃' X Y Z i j k n h := by
  simp [ιTensorObj₃', tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc,
    Linear.smul_comp]

/-- Scaling the last two factors of a homogeneous triple acts in bidegree `(j, k)`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj₃_tensorHom_scaleTensorObj (X Y Z : GradedObject I C)
    [HasTensor Y Z] [HasTensor X (tensorObj Y Z)]
    (u : I → I → R) (i j k n : I) (h : i + j + k = n) :
    ιTensorObj₃ X Y Z i j k n h ≫ tensorHom (𝟙 X) (scaleTensorObj Y Z u) n =
      u j k • ιTensorObj₃ X Y Z i j k n h := by
  simp [ιTensorObj₃, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Linear.smul_comp]

end Triple

section Unit

variable [DecidableEq I] [Limits.HasInitial C]

/-- A scalar function normalized on the left acts trivially when the first object is the unit. -/
lemma scaleTensorObj_tensorUnit_left
    [∀ X, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    (X : GradedObject I C) [HasTensor tensorUnit X]
    (u : I → I → R) (hu : ∀ i, u 0 i = 1) :
    scaleTensorObj tensorUnit X u = 𝟙 _ := by
  ext n i j h
  by_cases hi : i = 0
  · subst hi
    simp [hu]
  · exact ((isInitialTensorUnitApply i hi).isInitialObj
      ((curriedTensor C).flip.obj (X j))).hom_ext _ _

/-- A scalar function normalized on the right acts trivially when the second object is the unit. -/
lemma scaleTensorObj_tensorUnit_right
    [∀ X, Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    (X : GradedObject I C) [HasTensor X tensorUnit]
    (u : I → I → R) (hu : ∀ i, u i 0 = 1) :
    scaleTensorObj X tensorUnit u = 𝟙 _ := by
  ext n i j h
  by_cases hj : j = 0
  · subst hj
    simp [hu]
  · exact ((isInitialTensorUnitApply j hj).isInitialObj
      ((curriedTensor C).obj (X i))).hom_ext _ _

end Unit

end CategoryTheory.GradedObject.Monoidal
