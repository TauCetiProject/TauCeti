/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.CoextendScalars
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.ModuleCat.KInjective

/-!
# Derived coextension of scalars and its counit

Restriction of scalars along a ring homomorphism `f : R →+* S` is exact. On the unbounded
derived categories of modules, it has a right adjoint given by total right derived coextension
of scalars. Coextension sends a K-injective replacement `I` to `Hom_R(S, I)` degreewise. The
counit is induced by evaluating at `1` on each term of the replacement.

When `S` is projective over `R`, coextension is exact, so the replacement is unnecessary.

## References

* [Stacks Project, Section 48.3](https://stacks.math.columbia.edu/tag/0A9D)
-/

public section

open CategoryTheory Limits DerivedCategory

universe u₁ u₂ v w w'

namespace ModuleCat

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)

variable [HasDerivedCategory.{w} (ModuleCat.{max u₂ v} S)]
  [HasDerivedCategory.{w'} (ModuleCat.{max u₂ v} R)]
  [TauCeti.HasKInjectiveResolutions (ModuleCat.{max u₂ v} R)]

/-- Derived restriction of scalars is left adjoint to total right derived coextension. -/
noncomputable abbrev derivedRestrictCoextendScalarsAdj :
    (restrictScalars.{max u₂ v} f).mapDerivedCategory ⊣
      (coextendScalars.{u₁, u₂, max u₂ v} f).rightDerivedFunctor :=
  (restrictCoextendScalarsAdj.{v, u₁, u₂} f).mapDerivedCategoryAdjunction

end ModuleCat
