/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory
public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Equivalence

/-!
# Comparison of implicit 2-functors with the globular equivalence

For an implicit 2-category, the vertical path category is discrete, so
`TauCeti.StrictDoubleCategory.discreteVerticalFunctorEquiv` identifies strict double functors
out of it with strict 2-functors out of its horizontal bicategory. Passing from a
generator-preserving `ImplicitTwoFunctor` to its underlying strict double functor agrees with
applying the inverse of `discreteVerticalFunctorEquiv` to the underlying strict 2-functor.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂

namespace TauCeti.ImplicitTwoFunctor

open CategoryTheory StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂}
  {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁}
  {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}

/-- The underlying strict double functor of `toDoubleFunctor` agrees with the inverse of
`StrictDoubleCategory.discreteVerticalFunctorEquiv` on the underlying strict 2-functor. -/
theorem toDoubleFunctor_toStrictDoubleFunctor (F : ImplicitTwoFunctor D₁ D₂) :
    F.toDoubleFunctor.toStrictDoubleFunctor =
      StrictDoubleCategory.discreteVerticalFunctorEquiv.symm F.toStrictPseudofunctor := by
  apply StrictDoubleCategory.discreteVerticalFunctorEquiv.injective
  simp only [StrictDoubleCategory.discreteVerticalFunctorEquiv_apply, Equiv.apply_symm_apply,
    toDoubleFunctor_mapHorizontalBicategory]

end TauCeti.ImplicitTwoFunctor
