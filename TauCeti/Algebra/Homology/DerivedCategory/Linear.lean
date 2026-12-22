/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Homology.HomotopyCategory.Linear

/-!
# Homology on the derived category is linear

For an `R`-linear abelian category `C`, Mathlib makes the derived category `D(C)` an `R`-linear
category. Taking cohomology in a fixed degree is then an `R`-linear functor `D(C) ⥤ C`. In
particular, multiplication by a scalar `r` on an object `M` of `D(C)` induces multiplication by `r`
on every cohomology object `Hⁿ(M)`.

## Implementation notes

Cohomology on `D(C)` is induced by cohomology on the homotopy category
(`DerivedCategory.homologyFunctorFactorsh`), which is `R`-linear, and a functor out of a
localization is linear as soon as its composite with the localization functor is
(`CategoryTheory.Localization.functor_linear_iff`).
-/

public section

open CategoryTheory

namespace DerivedCategory

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
  [HasDerivedCategory C]

/-- Taking cohomology in a fixed degree on the derived category is a linear functor. -/
instance (n : ℤ) : (homologyFunctor C n).Linear R :=
  have : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n) (homologyFunctor C n) :=
    ⟨homologyFunctorFactorsh C n⟩
  (Localization.functor_linear_iff Qh (HomotopyCategory.quasiIso C _) R
    (HomotopyCategory.homologyFunctor C _ n) (homologyFunctor C n)).1 inferInstance

end DerivedCategory
