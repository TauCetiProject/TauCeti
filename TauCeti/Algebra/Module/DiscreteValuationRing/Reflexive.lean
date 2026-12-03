/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import TauCeti.Algebra.Module.Injective.Bidual
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import TauCeti.Algebra.Module.Injective.Reflexive
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.LocalRing.Quotient

/-!
# Reflexivity over truncated discrete valuation rings

Every module over `R ⧸ 𝔪 ^ k`, for a discrete valuation ring `R` with maximal ideal `𝔪`, is
reflexive exactly when it is finitely generated. The converse to finite-module biduality uses
self-injectivity and the nilpotence of the maximal ideal of the quotient. This gives a
finiteness criterion for cohomology under biduality with truncated coefficients.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Lemma B.1.1.
-/

public section

open IsLocalRing

namespace TauCeti

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Every truncation of a discrete valuation ring is self-injective. -/
instance quotientMaximalIdealPow_injective (k : ℕ) :
    Module.Injective (R ⧸ maximalIdeal R ^ k) (R ⧸ maximalIdeal R ^ k) := by
  apply Module.Injective.quotient_self
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact fun h ↦ IsDiscreteValuationRing.not_a_field R ((Ideal.pow_eq_bot hk.ne').mp h)

/-- A module over a discrete valuation ring modulo a power of its maximal ideal is reflexive
exactly when it is finitely generated. The exponent may be zero, when all modules are trivial. -/
theorem isReflexive_quotient_maximalIdeal_pow_iff (k : ℕ) (M : Type*) [AddCommGroup M]
    [Module (R ⧸ maximalIdeal R ^ k) M] :
    Module.IsReflexive (R ⧸ maximalIdeal R ^ k) M ↔
      Module.Finite (R ⧸ maximalIdeal R ^ k) M := by
  cases k with
  | zero =>
    let A := R ⧸ maximalIdeal R ^ 0
    have : Subsingleton A := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    have : Subsingleton M := Module.subsingleton A M
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  | succ k =>
    exact Module.isReflexive_iff_finite_of_artinian_local_of_injective
      (R ⧸ maximalIdeal R ^ (k + 1)) M

end TauCeti
