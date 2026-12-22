/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The quadratic residue symbol over `ℚ` is the Jacobi symbol

For an integer `a` and an odd natural number `b`, the ideal-theoretic power residue symbol
`(a / (b))_2` of the number field `ℚ` is the Jacobi symbol `J(a | b)`.

## Main results

* `Ideal.powerResidueSymbolIdeal_two_natCast_rat`: the comparison with the Jacobi symbol. No
  coprimality is assumed: both symbols vanish when `a` and `b` have a common factor.
-/

public section

open NumberField

open scoped NumberTheorySymbols

namespace Ideal

/-- At an odd prime `p`, the quadratic residue symbol over `ℚ` is the Legendre symbol. -/
private theorem powerResidueSymbol_two_natCast_rat (a : ℤ) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    [(span {(p : 𝓞 ℚ)}).IsMaximal] :
    powerResidueSymbol (span {(p : 𝓞 ℚ)}) 2 (a : 𝓞 ℚ ⧸ span {(p : 𝓞 ℚ)}) = legendreSym p a := by
  have hN : absNorm (span {(p : 𝓞 ℚ)}) = p := by
    rw [absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hdvd (m : ℤ) : (m : 𝓞 ℚ ⧸ span {(p : 𝓞 ℚ)}) = 0 ↔ (p : ℤ) ∣ m := by
    rw [← map_intCast (Quotient.mk (span {(p : 𝓞 ℚ)})), Quotient.eq_zero_iff_mem,
      mem_span_singleton, ← Int.cast_natCast (R := 𝓞 ℚ) p,
      ← map_dvd_iff Rat.ringOfIntegersEquiv, map_intCast, map_intCast, Int.cast_id, Int.cast_id]
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha, Int.cast_zero,
      (hdvd a).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha), MulChar.map_zero]
  · rw [powerResidueSymbol_eq_iff (by
        rw [hN]; exact (Nat.coprime_primes Fact.out Nat.prime_two).mpr hp)
        (by exact_mod_cast legendreSym.sq_one p ha), hN, map_intCast, ← sub_eq_zero,
        ← Int.cast_pow, ← Int.cast_sub, hdvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        legendreSym.eq_pow, Int.cast_pow, sub_eq_zero]
    congr 1
    have := (Fact.out : p.Prime).odd_of_ne_two hp
    grind

/-- **The quadratic residue symbol over `ℚ` is the Jacobi symbol**: `(a / (b))_2 = J(a | b)` for
an integer `a` and an odd natural number `b`. -/
theorem powerResidueSymbolIdeal_two_natCast_rat (a : ℤ) {b : ℕ} (hb : Odd b) :
    powerResidueSymbolIdeal (span {(b : 𝓞 ℚ)}) 2 (a : 𝓞 ℚ ⧸ span {(b : 𝓞 ℚ)}) = J(a | b) := by
  induction b using Nat.recOnMul with
  | zero => simp at hb
  | one =>
    rw [span_singleton_eq_top.mpr (by simp), powerResidueSymbolIdeal_top, jacobiSym.one_right,
      Int.cast_one]
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : (span {(p : 𝓞 ℚ)}).IsMaximal := by
      refine ((span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr ?_).isMaximal
        (by simpa using hp.ne_zero)
      rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
      exact Nat.prime_iff_prime_int.mp hp
    rw [powerResidueSymbolIdeal_of_isMaximal, ← jacobiSym.legendreSym.to_jacobiSym]
    exact powerResidueSymbol_two_natCast_rat a (by rintro rfl; exact absurd hb (by decide))
  | mul m k ihm ihk =>
    obtain ⟨hm, hk⟩ := Nat.odd_mul.mp hb
    rw [Nat.cast_mul, ← span_singleton_mul_span_singleton,
      powerResidueSymbolIdeal_mul_right_intCast (by simpa using hm.pos.ne')
        (by simpa using hk.pos.ne'), ihm hm, ihk hk,
      jacobiSym.mul_right' a hm.pos.ne' hk.pos.ne', Int.cast_mul]

end Ideal
