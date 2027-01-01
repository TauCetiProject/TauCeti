/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The quadratic residue symbol over `ℚ` is the Jacobi symbol

For an integer `a` and an odd natural number `b`, the ideal-theoretic power residue symbol
`(a / (b))_2` of the number field `ℚ` is the Jacobi symbol `J(a | b)`.

## Main results

* `Ideal.powerResidueSymbolIdeal_natCast_two_eq_jacobiSym`: the comparison with the Jacobi symbol.
  No coprimality is assumed: both symbols vanish when `a` and `b` have a common factor.
-/

public section

open NumberField

open scoped NumberTheorySymbols

namespace Ideal

/-- At an odd prime `p`, the quadratic residue symbol over `ℚ` is the Legendre symbol. -/
private theorem powerResidueSymbol_natCast_two_eq_legendreSym (a : ℤ) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) [(span {(p : 𝓞 ℚ)}).IsMaximal] :
    powerResidueSymbol (span {(p : 𝓞 ℚ)}) 2 (a : 𝓞 ℚ ⧸ span {(p : 𝓞 ℚ)}) = legendreSym p a := by
  have hN : absNorm (span {(p : 𝓞 ℚ)}) = p :=
    RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ) p
  obtain ⟨e⟩ := nonempty_ringEquiv_zmod_of_absNorm_eq hN
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha, Int.cast_zero, ← map_intCast e, ha, map_zero,
      MulChar.map_zero]
  · rw [powerResidueSymbol_eq_iff (by
        rw [hN]; exact (Nat.coprime_primes Fact.out Nat.prime_two).mpr hp)
        (by exact_mod_cast legendreSym.sq_one p ha), hN, map_intCast, ← map_intCast e,
      ← map_intCast e a, ← map_pow, legendreSym.eq_pow]
    congr 2
    have := (Fact.out : p.Prime).odd_of_ne_two hp
    grind

/-- **The quadratic residue symbol over `ℚ` is the Jacobi symbol**: `(a / (b))_2 = J(a | b)` for
an integer `a` and an odd natural number `b`. -/
theorem powerResidueSymbolIdeal_natCast_two_eq_jacobiSym (a : ℤ) {b : ℕ} (hb : Odd b) :
    powerResidueSymbolIdeal (span {(b : 𝓞 ℚ)}) 2 (a : 𝓞 ℚ ⧸ span {(b : 𝓞 ℚ)}) =
      J(a | b) := by
  induction b using Nat.recOnMul with
  | zero => simp at hb
  | one =>
    rw [span_singleton_eq_top.mpr (by simp), powerResidueSymbolIdeal_top, jacobiSym.one_right,
      Int.cast_one]
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : (span {(p : 𝓞 ℚ)}).IsMaximal := isMaximal_of_prime_absNorm <| by
      rwa [RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ)]
    rw [powerResidueSymbolIdeal_of_isMaximal, ← jacobiSym.legendreSym.to_jacobiSym]
    exact powerResidueSymbol_natCast_two_eq_legendreSym a
      (by rintro rfl; exact absurd hb (by decide))
  | mul m k ihm ihk =>
    obtain ⟨hm, hk⟩ := Nat.odd_mul.mp hb
    rw [Nat.cast_mul, ← span_singleton_mul_span_singleton,
      powerResidueSymbolIdeal_mul_right_intCast (by simpa using hm.pos.ne')
        (by simpa using hk.pos.ne'), ihm hm, ihk hk,
      jacobiSym.mul_right' a hm.pos.ne' hk.pos.ne', Int.cast_mul]

end Ideal
