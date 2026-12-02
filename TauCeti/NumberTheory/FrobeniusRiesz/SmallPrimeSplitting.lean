/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.FrobeniusRiesz.AdmissiblePair
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.NumberField.CMField.SubfieldSplitting
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Splitting at the small primes of a cyclic CM host

For an admissible pair `(q, d)`, the congruences split `2`, `q` and the primes up to the
cutoff in the quadratic field of discriminant `−d`. In a CM host containing that field,
every place of the maximal real subfield over such a prime splits. This does not require
the host to be unramified over `ℚ` at the prime.

The cyclic-host splitting condition is used in L. Alpöge's `UpperTheory.Top.IsChiField`
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open NumberField Module

namespace TauCeti.IsAdmissibleAuxiliaryPair

/-- In a CM extension `E` containing a quadratic field `K` of discriminant `−d`, every prime
of the maximal real subfield of `E` above `2`, the first auxiliary prime, or a prime at most the
cutoff splits in `E`. In particular this includes the odd primes dividing a base conductor
whose odd prime factors are at most the cutoff. -/
theorem ncard_primesOver_eq_two_of_small_prime {B : ℝ} {a q d : ℕ}
    (h : IsAdmissibleAuxiliaryPair B a q d)
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [IsCMField E] [Algebra K E]
    (hK : finrank ℚ K = 2) (hD : discr K = -(d : ℤ)) {p : ℕ} (hp₀ : p ≠ 0)
    (hsmall : p = 2 ∨ p = q ∨ (p : ℝ) ≤ B)
    {w : Ideal (𝓞 (maximalRealSubfield E))} (hw : w ∈ (Ideal.span {(p : ℤ)}).primesOver _) :
    (w.primesOver (𝓞 E)).ncard = 2 := by
  have := hw.1
  have := hw.2
  have hp : p.Prime := Nat.prime_iff_prime_int.mpr <|
    (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr hp₀)).mp (w.isPrime_of_liesOver _)
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero
    (by rw [hD, neg_lt_zero]; exact_mod_cast h.d_prime.pos) hK
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have : IsCMField K := IsCMField.ofCMExtension ℚ K
  have : Fact p.Prime := ⟨hp⟩
  apply w.ncard_primesOver_eq_two_of_splitsIn_cmSubfield (K := K)
  rw [← Ideal.over_def w (Ideal.span {(p : ℤ)}), RingOfIntegers.rank, hK,
    ← Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK p,
    ← Int.cast_natCast, Multiquadratic.fundamentalDiscriminantChar_intCast, hD]
  exact h.kroneckerSym_eq_one hp hsmall

end TauCeti.IsAdmissibleAuxiliaryPair
