/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.AdicCompletion
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Uniformizers at unramified primes of the cyclotomic host

A rational prime `p` that divides neither the cyclotomic level `q₁ s` nor the quadratic
discriminant is unramified in the host `P.hostField s`. Hence `p` is a uniformizer in every
completion of the host above it. This applies in particular at primes inert in the quadratic
base, which are the primes used for the minuscule Hecke double cosets at marked primes.

## Main results

* `TauCeti.OneSidedBound.Parameters.valued_natCast_hostField_eq_exp_neg_one`: off the level and
  the discriminant, `p` has valuation `exp (-1)` at every host place above it.
* `TauCeti.OneSidedBound.Parameters.valued_natCast_hostField_eq_exp_neg_one_of_legendreSym`: the
  same at a prime inert in the quadratic base.

The statement follows `New.Data.IsMarked.valuation_natCast_eq_exp_neg_one` in
`New/UpperBound/Divisibility/MarkedPrimes.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`. The proof is
adapted from [TauCeti#50597](https://github.com/TauCetiProject/TauCeti/pull/50597) by sqrt-of-2.
-/

public section

open IsDedekindDomain Ideal NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- A rational prime off the cyclotomic level and the quadratic discriminant is a uniformizer
at every place of the cyclotomic host above it. -/
theorem valued_natCast_hostField_eq_exp_neg_one (P : Parameters) {s p : ℕ}
    (hlevel : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d)
    (w : HeightOneSpectrum (𝓞 (P.hostField s))) [w.asIdeal.LiesOver (span {(p : ℤ)})] :
    Valued.v (p : w.adicCompletion (P.hostField s)) = WithZero.exp (-1) := by
  have := w.isMaximal
  have hp : p.Prime := w.asIdeal.prime_of_isMaximal_of_liesOver
  -- The quadratic base is unramified at `p`, since `p` does not divide its discriminant `-d`.
  have hcop : (discr P.baseField).natAbs.Coprime p := by
    rw [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    exact fun h ↦ hd ((Nat.dvd_prime P.prime_d).mp h |>.resolve_left hp.ne_one)
  have : Algebra.IsUnramifiedAt ℤ (w.asIdeal.under (𝓞 P.baseField)) :=
    (coprime_natAbs_discr_iff_isUnramifiedIn hp).mp hcop _ inferInstance inferInstance
  -- The cyclotomic step is unramified at `w`, since `w` does not contain the level.
  have hq : (P.q₁ s : 𝓞 (P.hostField s)) ∉ w.asIdeal := by
    simpa using (w.asIdeal.algebraMap_mem_iff_dvd_of_liesOver (P.q₁ s : ℤ)).not.mpr
      (Int.natCast_dvd_natCast.not.mpr hlevel)
  have := w.asIdeal.isUnramifiedAt_int_of_isCyclotomicExtension (K := P.baseField) hq
  rw [w.valued_natCast_eq_exp_neg_ramificationIdx, ramificationIdx_eq_one_of_isUnramifiedAt,
    Nat.cast_one]

/-- A rational prime inert in the quadratic base is a uniformizer at every place of the
cyclotomic host above it. -/
theorem valued_natCast_hostField_eq_exp_neg_one_of_legendreSym (P : Parameters) {s p : ℕ}
    (hinert : legendreSym P.d p = -1)
    (w : HeightOneSpectrum (𝓞 (P.hostField s))) [w.asIdeal.LiesOver (span {(p : ℤ)})] :
    Valued.v (p : w.adicCompletion (P.hostField s)) = WithZero.exp (-1) := by
  refine P.valued_natCast_hostField_eq_exp_neg_one ?_ ?_ w
  · intro h
    have := P.legendreSym_eq_one_of_dvd_q₁ h
    omega
  · rintro rfl
    rw [(legendreSym.eq_zero_iff P.d _).mpr (by simp)] at hinert
    omega

end TauCeti.OneSidedBound.Parameters
