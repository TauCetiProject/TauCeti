/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.PowerReciprocity
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Quadratic
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Rational
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

/-!
# Quadratic reciprocity from the general power reciprocity law

For `K = ℚ` and `n = 2` the general power reciprocity law
`NumberField.RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq` is Jacobi's quadratic reciprocity
law. For odd coprime natural numbers `a` and `b` the residue symbols are Jacobi symbols, the real
place contributes nothing because `a` is positive, and the place `2` contributes the Hilbert symbol
`(a, b)_2 = (-1) ^ (a / 2 * (b / 2))`.
-/

public section

namespace TauCeti.PowerReciprocityExample

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum _root_.NumberField Rat.HeightOneSpectrum

open scoped NumberTheorySymbols

/-- The place of `ℚ` above a prime `p` is the only one containing `p`. -/
private theorem natCast_mem_asIdeal_iff (v : HeightOneSpectrum (𝓞 ℚ)) (p : Nat.Primes) :
    ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal ↔ v = primesEquiv.symm p := by
  rw [natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_asIdeal,
    Nat.prime_dvd_prime_iff_eq (prime_natGenerator v) p.prop, Equiv.eq_symm_apply,
    ← coe_primesEquiv]
  exact Subtype.ext_iff.symm

/-- The norm-residue symbol of odd natural numbers at the place of `ℚ` above `2`. -/
theorem coe_normResidueSymbolAtFinitePlace_two_rat {a b : ℕ} (ha : Odd a) (hb : Odd b)
    {x y : ℚˣ} (hx : (x : ℚ) = a) (hy : (y : ℚ) = b) :
    ((normResidueSymbolAtFinitePlace (K := ℚ)
      (primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)) 2 x y : ℚˣ) : ℚ) =
        (-1) ^ (a / 2 * (b / 2)) := by
  have h : hilbertSymbol (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom x)
      (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom y) = (-1) ^ (a / 2 * (b / 2)) := by
    rw [← hilbertSymbol_natCast_natCast_padicTwo ha hb]
    congr 1 <;> ext <;> simp [hx, hy]
  rw [normResidueSymbolAtFinitePlace_two_eq, coe_intUnitsMulEquivRootsOfUnityTwo_apply,
    hilbertSymbol_unitAtFinitePlace_rat ⟨2, Nat.prime_two⟩ x y]
  exact (congrArg (fun s : ℤˣ ↦ ((s : ℤ) : ℚ)) h).trans (by push_cast; rfl)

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
    hab.cast ha.coprime_two_right.cast hb.coprime_two_right.cast
  have hJa := Ideal.powerResidueSymbolIdeal_two_natCast_rat a hb
  have hJb := Ideal.powerResidueSymbolIdeal_two_natCast_rat b ha
  rw [Int.cast_natCast] at hJa hJb
  simp only [map_natCast, hJa, hJb, map_intCast,
    fun v ↦ natCast_mem_asIdeal_iff v ⟨2, Nat.prime_two⟩, finprod_cond_eq_left] at h
  rw [Finset.prod_eq_one fun w _ ↦ hreal w _, mul_one,
    coe_normResidueSymbolAtFinitePlace_two_rat ha hb (by simp) (by simp)] at h
  -- The symbol `J(b | a)` is a sign, so it is its own inverse.
  rcases jacobiSym.eq_one_or_neg_one (a := b) (b := a) (by simpa using hab.symm) with hs | hs <;>
    rw [hs] at h ⊢ <;> rw [← Int.cast_inj (α := ℚ)] <;> simpa using h

end TauCeti.PowerReciprocityExample
