/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Projective
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Extension of scalars of projective graded modules

* `TauCeti.GradedModuleCat.projective_extendScalars_obj`: if `P` is projective over `A`, then
  `B ⊗[A] P` is projective as a graded `B`-module.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory TensorProduct

universe v uk uA uB

namespace GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

/-- Extension of scalars of a graded module that is projective over `A` is projective. -/
instance projective_extendScalars_obj (P : GradedModuleCat.{v} 𝒜) [Module.Projective A P] :
    Projective ((extendScalars hf).obj P) := by
  rw [extendScalars_obj]
  -- The underlying module of `extendScalarsObj hf P` is `B ⊗[A] P` by definition.
  have : Module.Projective B (extendScalarsObj hf P) :=
    inferInstanceAs (Module.Projective B (B ⊗[A] P))
  exact projective_of_module_projective (P := extendScalarsObj hf P)

end GradedModuleCat

end TauCeti
