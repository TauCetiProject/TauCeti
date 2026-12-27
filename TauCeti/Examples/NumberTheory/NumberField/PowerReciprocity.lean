/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.PowerReciprocity
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Rational
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Rational
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Quadratic reciprocity from the general power reciprocity law

For `K = ℚ` and `n = 2` the general power reciprocity law
`NumberField.RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq` is Jacobi's quadratic reciprocity
law. For odd coprime natural numbers `a` and `b` the residue symbols are Jacobi symbols, the real
place contributes nothing because `a` is positive, and the place `2` contributes the Hilbert symbol
`(a, b)_2 = (-1) ^ (a / 2 * (b / 2))`.
-/

open IsDedekindDomain.HeightOneSpectrum NumberField Rat.HeightOneSpectrum TauCeti

open scoped NumberTheorySymbols

/-- Jacobi's quadratic reciprocity law is the case `K = ℚ`, `n = 2` of the general power
reciprocity law. The statement is that of Mathlib's `jacobiSym.quadratic_reciprocity` for coprime
arguments, with the two symbols on the same side. -/
example {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a.Coprime b) :
    J(a | b) * J(b | a) = (-1) ^ (a / 2 * (b / 2)) := by
  have ha0 : (a : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.pos.ne'
  have hb0 : (b : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.pos.ne'
  have hreal (w : InfinitePlace ℚ) (y : ℚˣ) : w.normResidueSymbol 2
      (Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha.pos.ne')) y = 1 :=
    InfinitePlace.normResidueSymbol_eq_one_of_pos_left (IsTotallyReal.isReal w)
      (by simpa using ha.pos) y
  have h := RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq (K := ℚ) (n := 2) ha0 hb0
    hab.cast
  have hJa := Ideal.powerResidueSymbolIdeal_natCast_two_eq_jacobiSym a hb
  have hJb := Ideal.powerResidueSymbolIdeal_natCast_two_eq_jacobiSym b ha
  rw [Int.cast_natCast] at hJa hJb
  simp only [map_natCast, hJa, hJb, map_intCast,
    fun v ↦ natCast_prime_mem_asIdeal_iff_eq_primesEquiv_symm v ⟨2, Nat.prime_two⟩,
    finprod_cond_eq_left] at h
  rw [Finset.prod_eq_one fun w _ ↦ hreal w _, mul_one,
    coe_normResidueSymbolAtFinitePlace_two_rat ha hb (by simp) (by simp)] at h
  -- The symbol `J(b | a)` is a sign, so it is its own inverse.
  rcases jacobiSym.eq_one_or_neg_one (a := b) (b := a) (by simpa using hab.symm) with hs | hs <;>
    rw [hs] at h ⊢ <;> rw [← Int.cast_inj (α := ℚ)] <;> simpa using h
