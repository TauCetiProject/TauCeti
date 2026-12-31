/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Adic valuations of rational numbers in extensions of `ℤ`

The adic valuation of a nonzero rational number `q` at the prime `p` of `ℤ` is `exp (-v_p(q))`,
where `v_p` is Mathlib's `padicValRat`
(`Rat.HeightOneSpectrum.valuation_eq_exp_neg_padicValRat`). In an extension `B / ℤ` of Dedekind
domains the valuation of `q` at a prime `w` above `p` is therefore `exp (-e v_p(q))`, where `e` is
the ramification index of `w` over `ℤ`.

## Main results

* `Rat.HeightOneSpectrum.exists_liesOver_and_valuation_eq_exp_neg_padicValRat`: an ideal over `(p)`
  lies over a height-one prime of `ℤ` whose valuation on nonzero rationals is `exp (-v_p(q))`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_rat`: the valuation of a nonzero
  rational at a prime of an extension of `ℤ`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_natCast_zpow`: the valuation of a power
  of `p` at a prime above `p`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_two_eq_one`: `2` is a unit at the primes above an
  odd prime number.
-/

public section

open IsDedekindDomain WithZero

/-- An ideal `P` lying over the ideal `(p)` of `ℤ`, for a prime number `p`, lies over a height-one
prime `v` of `ℤ` such that the `v`-adic valuation of every nonzero rational number `q` is
`exp (-v_p(q))`. -/
theorem Rat.HeightOneSpectrum.exists_liesOver_and_valuation_eq_exp_neg_padicValRat {S : Type*}
    [Ring S] {p : ℕ} [hp : Fact p.Prime] (P : Ideal S) [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ v : IsDedekindDomain.HeightOneSpectrum ℤ, P.LiesOver v.asIdeal ∧
      ∀ q : ℚ, q ≠ 0 → v.valuation ℚ q = exp (-padicValRat p q) := by
  let v : IsDedekindDomain.HeightOneSpectrum ℤ := primesEquiv.symm ⟨p, hp.out⟩
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := asIdeal_primesEquiv_symm ⟨p, hp.out⟩
  have hvp : natGenerator v = p := natGenerator_primesEquiv_symm ⟨p, hp.out⟩
  exact ⟨v, hv ▸ inferInstance, fun q hq ↦ by rw [valuation_eq_exp_neg_padicValRat v hq, hvp]⟩

namespace IsDedekindDomain.HeightOneSpectrum

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L]

/-- Let `w` be a prime above `p` of an extension `B` of `ℤ`, with fraction field `L`. The `w`-adic
valuation of a nonzero rational number `q` is `exp (-e v_p(q))`, where `e` is the ramification index
of `w` over `ℤ`. -/
theorem valuation_algebraMap_rat (w : HeightOneSpectrum B) {p : ℕ} [Fact p.Prime]
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {q : ℚ} (hq : q ≠ 0) :
    w.valuation L (algebraMap ℚ L q) =
      exp (-(w.asIdeal.ramificationIdx ℤ * padicValRat p q)) := by
  obtain ⟨v, _, hv⟩ :=
    Rat.HeightOneSpectrum.exists_liesOver_and_valuation_eq_exp_neg_padicValRat (p := p) w.asIdeal
  have : CharZero L := algebraRat.charZero L
  have : CharZero B := (RingHom.charZero_iff (IsFractionRing.injective B L)).mpr inferInstance
  rw [← valuation_liesOver L v w, hv q hq, ← exp_nsmul]
  simp

/-- Let `w` be a prime above `p` of an extension `B` of `ℤ`, with fraction field `L`. The `w`-adic
valuation of `p ^ k`, for an integer `k`, is `exp (-e k)`, where `e` is the ramification index of
`w` over `ℤ`. -/
theorem valuation_algebraMap_natCast_zpow (w : HeightOneSpectrum B) {p : ℕ} [hp : Fact p.Prime]
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (k : ℤ) :
    w.valuation L (algebraMap ℚ L ((p : ℚ) ^ k)) = exp (-(w.asIdeal.ramificationIdx ℤ * k)) := by
  rw [w.valuation_algebraMap_rat (p := p) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
    padicValRat.zpow, padicValRat.self hp.out.one_lt, mul_one]

omit [Algebra ℚ L] in
/-- The element `2` is a unit at the primes above an odd prime number. -/
theorem valuation_two_eq_one (w : HeightOneSpectrum B) {p : ℕ} [hp : Fact p.Prime]
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp2 : p ≠ 2) : w.valuation L 2 = 1 := by
  rw [← map_ofNat (algebraMap B L) 2]
  exact w.valuation_eq_one_iff_notMem.mpr (w.asIdeal.two_notMem_of_liesOver hp.out hp2)

end IsDedekindDomain.HeightOneSpectrum
