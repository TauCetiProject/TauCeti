/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.CoefficientBiduality.Basic
public import TauCeti.Algebra.Module.DiscreteValuationRing.Reflexive

/-!
# Derived biduality over truncated discrete valuation rings

Over `A = R ⧸ 𝔪 ^ k` for a discrete valuation ring `R`, the biduality map
`TauCeti.derivedBidual` at `A[0]` is invertible exactly for objects with finitely generated
cohomology in every degree. This combines the
calculation of derived biduality over self-injective coefficients with the reflexivity
criterion for modules over the truncation.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Lemma B.1.2(1).
-/

public section

open CategoryTheory IsLocalRing

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (k : ℕ)

local notation "A" => R ⧸ maximalIdeal R ^ k

/-- The derived biduality map at `A[0]` over a truncated discrete valuation ring `A` is invertible
exactly when each cohomology module is finitely generated. The assertion includes unbounded objects
and the zero exponent. -/
theorem isIso_derivedBidual_coefficient_app_quotient_maximalIdeal_pow_iff
    [HasDerivedCategory.{v} (ModuleCat.{u} A)] (X : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((derivedBidual A
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))).app X) ↔
      ∀ n : ℤ, Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X) := by
  rw [isIso_derivedBidual_coefficient_app_iff]
  exact forall_congr' fun n ↦ isReflexive_quotient_maximalIdeal_pow_iff R k _

end TauCeti
