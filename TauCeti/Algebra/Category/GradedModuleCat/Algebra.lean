/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Monoidal
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Graded algebras as monoid objects

A graded algebra over an internally graded commutative ring determines a monoid object
in its category of graded modules. Its multiplication uses the balanced tensor over the
whole coefficient ring; its unit is that ring with its regular grading. Commutative
algebras give commutative monoid objects for the unsigned symmetry.

This is the graded counterpart of Mathlib's
`ModuleCat.MonModuleEquivalenceAlgebra.inverseObj`. The balanced tensor and its
coherence maps are those of `GradedModuleCat.Monoidal`.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MonoidalCategory TensorProduct

universe u

section Algebra

variable {k : Type*} {A B : Type u} [CommRing k] [CommRing A] [Ring B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (ℬ : ℤ → Submodule k B) [GradedAlgebra ℬ] [SetLike.GradedSMul 𝒜 ℬ]

/-- A graded algebra, regarded as a graded module over its coefficient ring. -/
abbrev ofGradedAlgebra : GradedModuleCat 𝒜 where
  carrier := B
  grading := InternalGrading.ofDecomposition ℬ
  gradedSMul := by rw [InternalGrading.ofDecomposition_piece]; infer_instance

/-- The unit map of a graded algebra. -/
def algebraUnit : 𝟙_ (GradedModuleCat 𝒜) ⟶ ofGradedAlgebra 𝒜 ℬ := by
  have hunit : LinearMap.IsHomogeneous (Algebra.linearMap A B) 𝒜 ℬ 0 := by
    rw [LinearMap.isHomogeneous_def]
    intro p x hx
    have h1 : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
    have h : x • (1 : B) ∈ ℬ (p + 0) := SetLike.GradedSMul.smul_mem hx h1
    simpa only [Algebra.linearMap_apply, Algebra.smul_def, mul_one] using h
  exact ofHom (Algebra.linearMap A B) (by
    simpa only [tensorUnit_grading, InternalGrading.ofDecomposition_piece] using hunit)

/-- The balanced multiplication map of a graded algebra. -/
def algebraMul : ofGradedAlgebra 𝒜 ℬ ⊗ ofGradedAlgebra 𝒜 ℬ ⟶ ofGradedAlgebra 𝒜 ℬ :=
  tensorLift (LinearMap.mul A B) fun hx hy ↦ SetLike.mul_mem_graded hx hy

@[simp] theorem algebraUnit_apply (x : A) :
    (algebraUnit 𝒜 ℬ).hom x = algebraMap A B x := (rfl)

@[simp] theorem algebraMul_tmul (x y : B) :
    (algebraMul 𝒜 ℬ).hom (x ⊗ₜ[A] y) = x * y := by
  unfold algebraMul
  exact tensorLift_tmul (M := ofGradedAlgebra 𝒜 ℬ) (N := ofGradedAlgebra 𝒜 ℬ)
    (P := ofGradedAlgebra 𝒜 ℬ) (LinearMap.mul A B)
    (fun hx hy ↦ SetLike.mul_mem_graded hx hy) x y

/-- The unit and balanced multiplication satisfy the monoid-object laws. -/
instance instMonObjOfGradedAlgebra : MonObj (ofGradedAlgebra 𝒜 ℬ) where
  one := algebraUnit 𝒜 ℬ
  mul := algebraMul 𝒜 ℬ
  one_mul := by
    apply hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [hom_comp, LinearMap.comp_apply, whiskerRight_hom, leftUnitor_hom_hom]
    rw [LinearMap.rTensor_tmul, algebraMul_tmul, algebraUnit_apply]
    exact (Algebra.smul_def x y).symm
  mul_one := by
    apply hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [hom_comp, LinearMap.comp_apply, whiskerLeft_hom, rightUnitor_hom_hom]
    rw [LinearMap.lTensor_tmul, algebraMul_tmul, algebraUnit_apply]
    exact (Algebra.commutes y x).symm.trans (Algebra.smul_def y x).symm
  mul_assoc := by
    apply hom_ext
    apply TensorProduct.ext_threefold
    intro x y z
    simp only [hom_comp, LinearMap.comp_apply, whiskerRight_hom, whiskerLeft_hom,
      associator_hom_hom, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.rTensor_tmul, algebraMul_tmul, algebraMul_tmul]
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, algebraMul_tmul, algebraMul_tmul]
    exact mul_assoc x y z

open scoped MonObj in
/-- The monoid-object unit is the coefficient-algebra map. -/
@[simp] theorem ofGradedAlgebra_one : η[ofGradedAlgebra 𝒜 ℬ] = algebraUnit 𝒜 ℬ := (rfl)

open scoped MonObj in
/-- The monoid-object product is balanced algebra multiplication. -/
@[simp] theorem ofGradedAlgebra_mul : μ[ofGradedAlgebra 𝒜 ℬ] = algebraMul 𝒜 ℬ := (rfl)

end Algebra

variable {k : Type*} {A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (ℬ : ℤ → Submodule k B) [GradedAlgebra ℬ] [SetLike.GradedSMul 𝒜 ℬ]

/-- A commutative graded algebra is commutative for the unsigned tensor symmetry. -/
instance instIsCommMonObjOfGradedAlgebra : IsCommMonObj (ofGradedAlgebra 𝒜 ℬ) where
  mul_comm := by
    apply hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [hom_comp, LinearMap.comp_apply, ofGradedAlgebra_mul]
    rw [braiding_hom_tmul, algebraMul_tmul, algebraMul_tmul]
    exact mul_comm y x

end TauCeti.GradedModuleCat
