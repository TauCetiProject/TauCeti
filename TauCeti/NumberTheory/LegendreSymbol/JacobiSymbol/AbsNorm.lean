/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Jacobi symbols at absolute ideal norms

A height-one prime has absolute norm either zero or a power of the residue characteristic.
In the first case the Jacobi symbol is one by convention. In the second it is nonzero on
integers outside the prime.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

/-- The Jacobi symbol of an integer outside a height-one prime, taken at its absolute
norm, is nonzero. -/
theorem jacobiSym_absNorm_asIdeal_ne_zero {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {a : ℤ} (ha : (a : R) ∉ v.asIdeal) :
    jacobiSym a (Ideal.absNorm v.asIdeal) ≠ 0 := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  cases finite_or_infinite (R ⧸ v.asIdeal) with
  | inr h => rw [Nat.card_eq_zero_of_infinite, jacobiSym.zero_right]; exact one_ne_zero
  | inl h =>
    let := Fintype.ofFinite (R ⧸ v.asIdeal)
    let := Ideal.Quotient.field v.asIdeal
    obtain ⟨p, hp, n, hp', hcard⟩ := FiniteField.card' (R ⧸ v.asIdeal)
    refine jacobiSym.ne_zero ?_
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Nat.card_eq_fintype_card, hcard]
    refine (Nat.Coprime.pow_right _ (hp'.coprime_iff_not_dvd.mpr ?_).symm)
    intro h
    apply ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff _ p]
    exact Int.natCast_dvd.mpr h

end IsDedekindDomain.HeightOneSpectrum
