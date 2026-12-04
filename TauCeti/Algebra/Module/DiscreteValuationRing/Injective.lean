/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import TauCeti.Algebra.Module.Injective.PrincipalIdealRing

/-!
# Self-injectivity of truncated discrete valuation rings

For a discrete valuation ring `R` with maximal ideal `𝔪`, the quotient `R ⧸ 𝔪 ^ k` is injective
as a module over itself for every natural number `k`. This is the self-injectivity used in
Hansen–Kaletha–Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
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

end TauCeti
