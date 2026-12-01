/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Uniformizers for unramified primes of the cyclotomic host

Away from the quadratic discriminant and the cyclotomic level, a rational prime remains a
uniformizer in every completion of the host above it. In particular this applies at inert
primes of the quadratic base: they do not divide the cyclotomic level. It gives the
uniformizer used in the minuscule Hecke double coset at a marked prime.

This is the uniformizer calculation of `New.Data.IsMarked.valuation_natCast_eq_exp_neg_one`
in `New/UpperBound/Divisibility/MarkedPrimes.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`. The passage from
an integer-ring valuation to the valuation on the completion uses the same cast comparison as
`IsDedekindDomain.HeightOneSpectrum.natCastValuation_completion_eq_multiplicity_span`.
-/

public section

open IsDedekindDomain Ideal NumberField WithZero
open scoped algebraMap

namespace TauCeti.OneSidedBound.Parameters

/-- A rational prime off the cyclotomic level and the quadratic discriminant is a uniformizer
at any place above it in the cyclotomic host. -/
theorem host_valuation_natCast_eq_exp_neg_one (P : Parameters) {s p : ℕ}
    (hlevel : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d)
    (w : HeightOneSpectrum (𝓞 (P.hostField s))) [w.asIdeal.LiesOver (span {(p : ℤ)})] :
    Valued.v (p : w.adicCompletion (P.hostField s)) = exp (-1) := by
  have hw := w.asIdeal.over_def (span {(p : ℤ)})
  have hp₀ : (p : ℤ) ≠ 0 := by
    rw [Ne, ← span_singleton_eq_bot, hw]
    exact under_ne_bot ℤ w.ne_bot
  have hp : p.Prime :=
    Nat.prime_iff_prime_int.mpr ((span_singleton_prime hp₀).mp (hw ▸ inferInstance))
  -- First rule out ramification in the quadratic base, then in the cyclotomic step.
  have hcop : (discr P.baseField).natAbs.Coprime p := by
    rw [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    exact fun h ↦ hd ((Nat.dvd_prime P.prime_d).mp h |>.resolve_left hp.ne_one)
  have hbase := (coprime_natAbs_discr_iff_isUnramifiedIn hp).mp hcop
  have hbottom : (w.asIdeal.under (𝓞 P.baseField)).LiesOver (span {(p : ℤ)}) :=
    inferInstance
  have : Algebra.IsUnramifiedAt ℤ (w.asIdeal.under (𝓞 P.baseField)) :=
    hbase _ inferInstance hbottom
  have hq : (P.q₁ s : 𝓞 (P.hostField s)) ∉ w.asIdeal := by
    simpa using (w.asIdeal.algebraMap_mem_iff_dvd_of_liesOver (P.q₁ s : ℤ)).not.mpr
      (Int.natCast_dvd_natCast.not.mpr hlevel)
  have := w.asIdeal.isUnramifiedAt_int_of_isCyclotomicExtension (K := P.baseField) hq
  have he := Ideal.ramificationIdx_eq_one w.asIdeal ℤ
  let E := P.hostField s
  calc
    Valued.v (p : w.adicCompletion E) =
        Valued.v (algebraMap (𝓞 E) (w.adicCompletion E) (p : 𝓞 E)) := by simp only [map_natCast]
    _ = w.valuation E (p : 𝓞 E) := w.valuedAdicCompletion_eq_valuation (K := E) (p : 𝓞 E)
    _ = w.intValuation (p : 𝓞 E) := w.valuation_of_algebraMap (K := E) (p : 𝓞 E)
    _ = exp (-1) := by simpa [he] using w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p)

/-- In particular, a rational prime inert in the quadratic base is a uniformizer at every
host place above it, including the places used to define the marked-prime Hecke operators. -/
theorem host_valuation_natCast_eq_exp_neg_one_of_legendreSym_eq_neg_one
    (P : Parameters) {s p : ℕ} (hinert : legendreSym P.d p = -1)
    (w : HeightOneSpectrum (𝓞 (P.hostField s))) [w.asIdeal.LiesOver (span {(p : ℤ)})] :
    Valued.v (p : w.adicCompletion (P.hostField s)) = exp (-1) := by
  refine P.host_valuation_natCast_eq_exp_neg_one ?_ ?_ w
  · intro h
    have := P.legendreSym_eq_one_of_dvd_q₁ h
    omega
  · intro heq
    have : Fact P.d.Prime := ⟨P.prime_d⟩
    have hz : legendreSym P.d (P.d : ℤ) = 0 := (legendreSym.eq_zero_iff P.d _).mpr (by simp)
    rw [heq, hz] at hinert
    omega

end TauCeti.OneSidedBound.Parameters
