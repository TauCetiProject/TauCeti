/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.Basic

/-!
# Height-one primes of rings of integers of `ℚ`

Let `R` be a ring of integers of `ℚ` in the sense of `IsIntegralClosure R ℤ ℚ`, and let `v` be a
height-one prime of `R`, with rational prime `p = Rat.HeightOneSpectrum.natGenerator v`.
This file records that `HeightOneSpectrum R` is infinite and that its residue fields are finite,
identifies `v.asIdeal` with `(p)` and characterises ideals lying over it, and compares the `v`-adic
valuation with the `p`-adic valuation `padicValRat p`.

The ideal identities build on Mathlib's `Rat.HeightOneSpectrum.span_natGenerator` and the
bijection `Rat.HeightOneSpectrum.primesEquiv` (including its inverse ideal-transport construction
along `Rat.IsIntegralClosure.intEquiv R`).

## Main definitions

* `Rat.HeightOneSpectrum.primePlace hp`: the finite place of `ℚ` at a prime `p`, as a height-one
  prime of `ℤ`.

## Main results

* `Infinite (HeightOneSpectrum R)`: any ring of integers of `ℚ` has infinitely many height-one
  prime ideals.
* `Rat.HeightOneSpectrum.finite_quotient_asIdeal`: the residue field `R ⧸ v.asIdeal` is finite.
* `Rat.HeightOneSpectrum.fact_prime_natGenerator`: the rational prime `natGenerator v` of `v` is
  prime, as an instance.
* `Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator` and
  `Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm`: the height-one prime `v` is the ideal
  `(natGenerator v)`, and the height-one prime corresponding to `p` is `(p)`.
* `Rat.HeightOneSpectrum.asIdeal_primePlace`, `Rat.HeightOneSpectrum.natCast_mem_asIdeal_primePlace`
  and `Rat.HeightOneSpectrum.not_span_le_asIdeal_primePlace`: the ideal of the place at `p` is
  `(p)`, it contains `p`, and it does not contain `(N)` for `p ∤ N`.
* `Rat.HeightOneSpectrum.natGenerator_injective`: distinct height-one primes have distinct rational
  primes.
* `Rat.HeightOneSpectrum.liesOver_asIdeal_iff`: a proper ideal of an `R`-algebra lies over `v`
  exactly when it contains `natGenerator v`.
* `Rat.HeightOneSpectrum.intValuation_intCast_le_exp_neg_iff`: the `v`-adic valuation of an integer
  is at most `exp (-k)` exactly when `(natGenerator v) ^ k` divides it.
* `Rat.HeightOneSpectrum.valuation_natGenerator` and
  `Rat.HeightOneSpectrum.valuation_natGenerator_of_ne`: the rational prime `natGenerator v` has
  valuation `exp (-1)` at `v` and `1` at every other height-one prime.
* `Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast`: a squarefree integer has valuation at
  least `exp (-1)` at every height-one prime of any Dedekind domain with fraction field `ℚ`.
* `Rat.HeightOneSpectrum.valuation_eq_exp_neg_padicValRat`: the valuation of a nonzero rational
  number `x` at `v` is `exp (-v_p(x))`.
* `Rat.HeightOneSpectrum.valuation_eq_one_iff_padicValRat_eq_zero`: a nonzero rational number is
  a unit at `v` exactly when its `p`-adic valuation vanishes.
* `Rat.HeightOneSpectrum.valuation_eq_one_iff_not_dvd`: a rational number is a unit at `v` exactly
  when `natGenerator v` divides neither its numerator nor its denominator.
* `Rat.HeightOneSpectrum.valuation_intCast_div_le_one` and
  `Rat.HeightOneSpectrum.valuation_intCast_div_pow_le_one`: the rational number `a / b` is integral
  at `w` whenever `natGenerator w ∤ b` (via Mathlib's
  `IsDedekindDomain.HeightOneSpectrum.valuation_div_le_one_iff`), and in particular
  `a / p ^ k` is integral at every height-one prime other than the one corresponding to `p`.
-/

public section

open IsDedekindDomain

namespace TauCeti

/-- Any ring of integers of `ℚ` has infinitely many height-one prime ideals, in bijection with the
rational primes. -/
instance {R : Type*} [CommRing R] [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ] :
    Infinite (HeightOneSpectrum R) :=
  Infinite.of_surjective _
    ((HeightOneSpectrum.equivOfRingEquiv (Rat.IsIntegralClosure.intEquiv R)).trans
      (Rat.HeightOneSpectrum.primesEquiv (R := ℤ))).surjective

end TauCeti

namespace Rat.HeightOneSpectrum

variable {R : Type*} [CommRing R] [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ]

/-- The residue fields of a ring of integers of `ℚ` at its height-one primes are finite. -/
instance finite_quotient_asIdeal (v : HeightOneSpectrum R) : Finite (R ⧸ v.asIdeal) := by
  have := (IsIntegralClosure.intEquiv R).toMulEquiv.isDomain ℤ
  have : Module.Finite ℤ R :=
    .equiv (IsIntegralClosure.intEquiv R).symm.toAddEquiv.toIntLinearEquiv
  have := Ring.HasFiniteQuotients.of_module_finite ℤ R
  exact Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- The rational prime of a height-one prime of the ring of integers of `ℚ` is prime. -/
instance fact_prime_natGenerator (v : HeightOneSpectrum R) : Fact (natGenerator v).Prime :=
  ⟨prime_natGenerator v⟩

/-- A height-one prime of a ring of integers of `ℚ` is generated by its rational prime. -/
theorem asIdeal_eq_span_natGenerator (v : HeightOneSpectrum R) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : R)} := by
  simpa [Ideal.map_span] using
    (congrArg (Ideal.map ((IsIntegralClosure.intEquiv R).symm : ℤ →+* R))
      (span_natGenerator v)).symm

/-- Distinct height-one primes have distinct rational primes. -/
theorem natGenerator_injective : Function.Injective (natGenerator (R := R)) := fun v w h ↦
  HeightOneSpectrum.asIdeal_injective <| by
    rw [asIdeal_eq_span_natGenerator, asIdeal_eq_span_natGenerator, h]

/-- A proper ideal `P` of an `R`-algebra lies over a height-one prime `v` of `R` exactly when
the rational prime `natGenerator v` belongs to `P`. -/
theorem liesOver_asIdeal_iff {S : Type*} [Semiring S] [Algebra R S] {P : Ideal S}
    (hP : P ≠ ⊤) (v : HeightOneSpectrum R) :
    P.LiesOver v.asIdeal ↔ (natGenerator v : S) ∈ P := by
  have := Ring.DimensionLEOne.of_ringEquiv (IsIntegralClosure.intEquiv R)
  have hmax := v.isPrime.isMaximal v.ne_bot
  rw [Ideal.liesOver_iff, hmax.eq_iff_le (Ideal.comap_ne_top _ hP), asIdeal_eq_span_natGenerator]
  simp

section PrimesEquiv

variable [IsDedekindDomain R]

/-- The rational prime corresponding to `v` under `primesEquiv` is `natGenerator v`. -/
-- Deliberately `(rfl)` rather than `rfl` so `dsimp` does not rewrite inside dependent arguments
-- such as `Set.unit {v | (primesEquiv v : ℕ) ∈ S} ℚ`.
@[simp]
theorem coe_primesEquiv (v : HeightOneSpectrum R) : (primesEquiv v : ℕ) = natGenerator v :=
  (rfl)

/-- The rational prime of the height-one prime corresponding to `p` under `primesEquiv` is `p`. -/
@[simp]
theorem natGenerator_primesEquiv_symm (p : Nat.Primes) :
    natGenerator ((primesEquiv (R := R)).symm p) = p := by
  rw [← coe_primesEquiv, Equiv.apply_symm_apply]

/-- The height-one prime of `R` corresponding to the prime `p` under `primesEquiv` is the ideal
`(p)`. -/
@[simp]
theorem asIdeal_primesEquiv_symm (p : Nat.Primes) :
    ((primesEquiv (R := R)).symm p).asIdeal = Ideal.span {((p : ℕ) : R)} := by
  rw [asIdeal_eq_span_natGenerator, natGenerator_primesEquiv_symm]

/-- The finite place of `ℚ` at a prime `p`, as a height-one prime of `ℤ`. -/
noncomputable abbrev primePlace {p : ℕ} (hp : p.Prime) : HeightOneSpectrum ℤ :=
  (primesEquiv (R := ℤ)).symm ⟨p, hp⟩

/-- The prime ideal of the place at `p` is `p ℤ`. -/
theorem asIdeal_primePlace {p : ℕ} (hp : p.Prime) :
    (primePlace hp).asIdeal = Ideal.span {(p : ℤ)} :=
  asIdeal_primesEquiv_symm (R := ℤ) ⟨p, hp⟩

/-- The prime `p` lies in the ideal of the place at `p`. -/
theorem natCast_mem_asIdeal_primePlace {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∈ (primePlace hp).asIdeal :=
  asIdeal_primePlace hp ▸ Ideal.mem_span_singleton_self _

/-- For a prime `p ∤ N`, the ideal `(N)` is not contained in the ideal of the place at `p`. -/
theorem not_span_le_asIdeal_primePlace {N p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    ¬ Ideal.span {(N : ℤ)} ≤ (primePlace hp).asIdeal := by
  rw [Ideal.span_singleton_le_iff_mem, asIdeal_primePlace, Ideal.mem_span_singleton,
    Int.natCast_dvd_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd hp).mp hpN

end PrimesEquiv

section Valuation

/-- The valuation of an integer at a height-one prime `v` of `R` is at most `exp (-k)` exactly when
the `k`-th power of the rational prime of `v` divides it. -/
theorem intValuation_intCast_le_exp_neg_iff [IsDedekindDomain R] (v : HeightOneSpectrum R)
    {n : ℤ} {k : ℕ} :
    v.intValuation (n : R) ≤ WithZero.exp (-(k : ℤ)) ↔ (natGenerator v : ℤ) ^ k ∣ n := by
  simp [v.intValuation_le_pow_iff_mem, asIdeal_eq_span_natGenerator v, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← map_dvd_iff (IsIntegralClosure.intEquiv R)]

variable [IsDedekindDomain R] [IsFractionRing R ℚ]

/-- The rational prime of a height-one prime `v` of `R` is a uniformizer at `v`: its valuation
there is `exp (-1)`. -/
@[simp]
theorem valuation_natGenerator (v : HeightOneSpectrum R) :
    v.valuation ℚ (natGenerator v) = WithZero.exp (-1) := by
  rw [← map_natCast (algebraMap R ℚ), v.valuation_of_algebraMap]
  refine v.intValuation_singleton ?_ (asIdeal_eq_span_natGenerator v)
  intro h
  exact (prime_natGenerator v).ne_zero (by simpa using congrArg (IsIntegralClosure.intEquiv R) h)

/-- The rational prime of a height-one prime `v` of `R` has valuation `1` at every other
height-one prime of `R`. -/
theorem valuation_natGenerator_of_ne {v w : HeightOneSpectrum R} (hw : w ≠ v) :
    w.valuation ℚ (natGenerator v) = 1 := by
  rw [← map_natCast (algebraMap R ℚ), w.valuation_of_algebraMap]
  exact w.intValuation_eq_one_of_span_singleton_eq_pow hw (n := 1)
    (by rw [pow_one, asIdeal_eq_span_natGenerator])

omit [IsIntegralClosure R ℤ ℚ] in
/-- A squarefree integer vanishes to order at most one at every height-one prime of any Dedekind
domain `R` with fraction field `ℚ`: its valuation there is at least `exp (-1)`. -/
theorem exp_neg_one_le_valuation_intCast (v : HeightOneSpectrum R) {n : ℤ}
    (hn : Squarefree n) : WithZero.exp (-1) ≤ v.valuation ℚ (n : ℚ) := by
  obtain ⟨u, hu, -⟩ := Valuation.existsUnique_heightOneSpectrum_valuation_eq ℤ
    (v.valuation_surjective ℚ) (fun r ↦ by simpa using (v.valuation ℚ).map_intCast_le_one r)
  rw [← hu, ← map_intCast (algebraMap ℤ ℚ), u.valuation_of_algebraMap, Int.cast_id]
  exact u.exp_neg_one_le_intValuation_of_squarefree hn

/-- The valuation of a nonzero rational number `x` at a height-one prime `v` of a ring of integers
of `ℚ` is `exp (-v_p(x))`, for `p` the rational prime corresponding to `v`. -/
theorem valuation_eq_exp_neg_padicValRat (v : HeightOneSpectrum R) {x : ℚ} (hx : x ≠ 0) :
    v.valuation ℚ x = WithZero.exp (-padicValRat (natGenerator v) x) := by
  have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).property⟩
  rw [Valuation.eq_of_isEquiv_of_surjective (v.valuation_surjective ℚ)
    (Rat.surjective_padicValuation _) (valuation_equiv_padicValuation v),
    Rat.padicValuation_of_ne_zero hx, coe_primesEquiv]

/-- A nonzero rational number is a unit at the height-one prime `v` exactly when its `p`-adic
valuation vanishes, for `p` the rational prime corresponding to `v`. -/
theorem valuation_eq_one_iff_padicValRat_eq_zero (v : HeightOneSpectrum R) {x : ℚ}
    (hx : x ≠ 0) : v.valuation ℚ x = 1 ↔ padicValRat (primesEquiv v) x = 0 := by
  have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).property⟩
  rw [(valuation_equiv_padicValuation v).eq_one_iff_eq_one]
  simp [Rat.padicValuation, hx]

/-- A rational number is a unit at the height-one prime `v` exactly when the rational prime
`natGenerator v` divides neither its numerator nor its denominator. -/
theorem valuation_eq_one_iff_not_dvd (v : HeightOneSpectrum R) {x : ℚ} :
    v.valuation ℚ x = 1 ↔ ¬natGenerator v ∣ x.num.natAbs ∧ ¬natGenerator v ∣ x.den := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valuation_eq_one_iff_padicValRat_eq_zero v hx, coe_primesEquiv, padicValRat.eq_zero_iff hx]

/-- The rational number `a / b` is integral at a height-one prime `w` of `R` whenever the rational
prime `natGenerator w` does not divide `b`. -/
theorem valuation_intCast_div_le_one (w : HeightOneSpectrum R) (a : ℤ) {b : ℤ}
    (hb : ¬(natGenerator w : ℤ) ∣ b) : w.valuation ℚ (a / b) ≤ 1 := by
  have hb' : (b : R) ∉ w.asIdeal := by
    rw [← Ideal.apply_mem_of_equiv_iff (f := IsIntegralClosure.intEquiv R), map_intCast,
      ← span_natGenerator, Ideal.mem_span_singleton]
    exact hb
  simpa only [map_intCast] using
    (w.valuation_div_le_one_iff ℚ (a : R) (b := (b : R)) (fun h ↦ hb' (h ▸ w.asIdeal.zero_mem))
      (absurd · hb')).2 hb'

/-- The rational number `a / p ^ k` is integral at every height-one prime `w` of `R` other than
the one corresponding to the prime `p`. -/
theorem valuation_intCast_div_pow_le_one {p : Nat.Primes} (a : ℤ) (k : ℕ)
    {w : HeightOneSpectrum R} (hw : w ≠ primesEquiv.symm p) :
    w.valuation ℚ (a / (p : ℕ) ^ k) ≤ 1 := by
  have hp : ¬natGenerator w ∣ p := fun h ↦ hw <|
    (Equiv.eq_symm_apply _).mpr <| Subtype.ext <|
      (Nat.prime_dvd_prime_iff_eq (prime_natGenerator w) p.property).mp h
  have hpk : ¬(natGenerator w : ℤ) ∣ (p : ℤ) ^ k := fun h ↦ hp <|
    (prime_natGenerator w).dvd_of_dvd_pow (by exact_mod_cast h)
  simpa using valuation_intCast_div_le_one w a hpk

end Valuation

end Rat.HeightOneSpectrum
