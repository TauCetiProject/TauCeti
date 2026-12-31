/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Homology.DerivedCategory.CoefficientBiduality.Basic

import TauCeti.Algebra.Module.Injective.Reflexive

/-!
# Derived biduality over self-injective Artinian local rings

Over a self-injective commutative Artinian local ring `R`, the derived biduality map
`TauCeti.derivedBidual` at `R[0]` is invertible
exactly for objects with finitely generated cohomology in every degree, by
`TauCeti.isIso_derivedBidual_coefficient_app_iff_finite`.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Lemma B.1.2(1), for truncated discrete valuation rings.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

/-- Over a self-injective commutative Artinian local ring `R`, derived biduality at `R[0]` is
invertible exactly when every cohomology module is finitely generated. -/
theorem isIso_derivedBidual_coefficient_app_iff_finite (R : Type u) [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] [Module.Injective R R]
    [HasDerivedCategory.{v} (ModuleCat.{u} R)] (X : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((derivedBidual R
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))).app X) ↔
      ∀ n : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj X) := by
  rw [isIso_derivedBidual_coefficient_app_iff]
  exact forall_congr' fun n ↦ Module.isReflexive_iff_finite_of_artinian_local_of_injective R _

end TauCeti
