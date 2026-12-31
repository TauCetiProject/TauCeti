/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction
public import TauCeti.RingTheory.Morita.Corner.Induction.Exact

/-!
# Exactness of graded induction into a corner

At every source module universe, graded corner induction preserves finite colimits. It also
preserves finite limits when its defining bimodule is projective over the source ring on the
right. Both results follow by comparing with ungraded corner induction.
-/

public section

open CategoryTheory Limits MulOpposite TauCeti.GradedModuleCat

namespace IsIdempotentElem

universe v

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} {he : IsIdempotentElem e} {he₀ : e ∈ ℬ 0} {φ : A →ₐ[k] he.Corner}
  {hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i}

/-- Graded induction preserves finite colimits at every source module universe, since the
forgetful functor reflects them and ungraded induction preserves them. -/
instance : PreservesFiniteColimits (he.gradedInductionFunctor.{v} he₀ φ hφ) :=
  have := preservesFiniteColimits_of_natIso (he.gradedInductionFunctorCompToModuleCatIso
    he₀ φ hφ).symm
  preservesFiniteColimits_of_reflects_of_preserves _ toModuleCat

/-- Graded induction preserves finite limits when its bimodule is projective as a right
module over the source ring. -/
instance [Module.Projective Aᵐᵒᵖ (he.InductionBimodule (RingHomClass.toRingHom φ))] :
    PreservesFiniteLimits (he.gradedInductionFunctor.{v} he₀ φ hφ) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (he.gradedInductionFunctorCompToModuleCatIso he₀ φ hφ)).1

end IsIdempotentElem
