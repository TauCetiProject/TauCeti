/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Singular cocycles are determined by their values on simplices

For a commutative ring `k` and a `k`-module `M`, an `M`-valued singular cochain of a space `X` is a
function on the singular simplices of `X` (`TauCeti.cochainValuesEquiv`). So two cocycles with the
same values on all simplices are equal.

## Main results

* `TopCat.singularCocycle_ext`: extensionality for singular cocycles.
-/

public section

open CategoryTheory MonoidalCategory Simplicial

universe w

namespace TopCat

/-- Singular cocycles with the same values on all simplices are equal. -/
theorem singularCocycle_ext {X : TopCat.{w}} {k : Type w} [CommRing k] {M : ModuleCat.{w} k} {p : ℕ}
    {a b : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k M).cycles p}
    (h : ∀ σ : (toSSet.obj X) _⦋p⦌,
      TauCeti.cochainValuesEquiv k M (toSSet.obj X) p
          ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k M).iCycles p a) σ =
        TauCeti.cochainValuesEquiv k M (toSSet.obj X) p
          ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k M).iCycles p b) σ) : a = b :=
  HomologicalComplex.moduleCat_iCycles_injective _ _
    ((TauCeti.cochainValuesEquiv k M (toSSet.obj X) p).injective (funext h))

end TopCat
