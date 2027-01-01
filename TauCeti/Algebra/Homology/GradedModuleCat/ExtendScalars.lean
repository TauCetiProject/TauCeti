/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Reduction
public import TauCeti.Algebra.Homology.GradedModuleCat.Minimal

/-!
# Scalar extension of minimal graded complexes

Graded extension of scalars along a map killing all positive pieces makes the differentials
of any minimal complex zero.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory TauCeti TauCeti.GradedModuleCat

universe v uk uA uB

namespace HomologicalComplex

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex (GradedModuleCat.{v} 𝒜) c}

/-- Extending the scalars of a minimal complex along a graded map `A → B` that kills the elements
of positive degree gives a complex with zero differentials. For a graded augmentation to `k` with
its trivial grading this gives the complex `k ⊗[A] K`. -/
theorem IsGradedMinimal.mapHomologicalComplex_extendScalars_d_eq_zero (hK : K.IsGradedMinimal)
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
    (hpos : ∀ i > 0, ∀ a ∈ 𝒜 i, algebraMap A B a = 0) (i j : ι) :
    (((extendScalars hf).mapHomologicalComplex c).obj K).d i j = 0 := by
  rw [Functor.mapHomologicalComplex_obj_d]
  exact extendScalars_map_eq_zero_of_positiveReduction_eq_zero hf hpos _
    (hK.positiveReduction_d_eq_zero i j)

end HomologicalComplex
