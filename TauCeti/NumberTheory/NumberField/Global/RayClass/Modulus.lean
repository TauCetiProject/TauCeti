/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away
public import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.NumberField.TotallyPositive

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient

/-!
# Moduli of a number field and multiplicative congruence

A **modulus** of a number field `K` is a pair consisting of a nonzero integral ideal of `𝓞 K` (the
finite part) and a finite set of real infinite places (the infinite part).  Moduli are the data
against which the congruence conditions defining ray classes are imposed: an element `x` of `Kˣ` is
*congruent to one modulo `𝔪`* when the finite part divides `x - 1` locally at each of its prime
divisors, and `x` is positive at each real place selected by the infinite part.

This file builds that vocabulary:

* the carrier `Modulus K`, its divisibility relation, its finite support and exponent function, the
  trivial modulus, purely finite moduli `Modulus.ofIdeal` and `Modulus.spanNat`, and the modulus
  with unit finite part and every real place;
* the predicate `IsCongrOne` and the subgroup `congruenceSubgroup` of `Kˣ` it cuts out, together
  with the larger subgroup `primeToSubgroup` of elements that are units at the primes dividing the
  finite part, and the subgroup `unitsCongruenceSubgroup` of `(𝓞 K)ˣ` obtained by restriction;
* the group `idealsPrimeTo 𝔪` of invertible fractional ideals and the monoid
  `integralIdealsPrimeTo 𝔪` of nonzero integral ideals that are prime to the finite part.

The last two are *abbreviations* for `TauCeti.NumberFieldArithmetic.idealsAway K 𝔪.support` and
`TauCeti.NumberFieldArithmetic.integralIdealsAway 𝔪.support`: there is exactly one group of
prime-to fractional ideals and one monoid of prime-to integral ideals, and both are the ones built
away from a finite set of primes.

## Main definitions

* `TauCeti.GlobalNumberFields.Modulus`: the carrier, with `Modulus.support`, `Modulus.exponent`,
  `Modulus.one`, `Modulus.ofIdeal`, `Modulus.spanNat`, and
  `TauCeti.GlobalNumberFields.narrowModulus`.
* `TauCeti.GlobalNumberFields.IsCongrOne`: multiplicative congruence to one modulo a modulus.
* `TauCeti.GlobalNumberFields.congruenceSubgroup`, `TauCeti.GlobalNumberFields.primeToSubgroup`,
  `TauCeti.GlobalNumberFields.unitsCongruenceSubgroup`: the subgroups of `Kˣ` and `(𝓞 K)ˣ` these
  conditions define.
* `TauCeti.GlobalNumberFields.unitsCongruenceTorsion`: the roots of unity congruent to one
  modulo a modulus.
* `TauCeti.GlobalNumberFields.unitsToPrimeToSubgroup`: the inclusion of `(𝓞 K)ˣ` into
  `primeToSubgroup 𝔪`.
* `TauCeti.GlobalNumberFields.idealsPrimeTo`,
  `TauCeti.GlobalNumberFields.integralIdealsPrimeTo`: ideals prime to the finite part, with the
  inclusion `TauCeti.GlobalNumberFields.integralIdealsPrimeToInclusion` along divisibility.

## Main results

* `TauCeti.GlobalNumberFields.Modulus.spanNat_pow_finitePart` identifies the finite part of
  `(pⁿ)` with `(p)ⁿ` for nonzero `p`, and `IsCoprime.spanNat_pow_finitePart` says that it is coprime
  to every ideal coprime to `(p)`.
* `TauCeti.GlobalNumberFields.Modulus.isCoprime_span_natCast_spanNat_finitePart_iff`: the ideal
  `(p)` is coprime to the finite part of `(n)` exactly when `p` and `n` are coprime.
* `TauCeti.GlobalNumberFields.Modulus.isCoprime_one_finitePart`: every ideal is coprime to the
  finite part of the trivial modulus.
* `TauCeti.GlobalNumberFields.Modulus.wellFounded_dvd_and_ne`: strict divisibility of moduli is
  well founded.
* `TauCeti.GlobalNumberFields.Modulus.mem_support_iff`: membership in the support is divisibility
  of the finite part.  `Modulus.support_one` and `Modulus.support_mono` are consequences.
* `TauCeti.GlobalNumberFields.Modulus.pow_exponent_dvd_finitePart` and
  `TauCeti.GlobalNumberFields.Modulus.mem_finitePart_of_forall_mem_pow_exponent`: the prime power
  prescribed by the exponent divides the finite part, and membership in the finite part is
  detected by those prime powers.
* `TauCeti.GlobalNumberFields.Modulus.exponent_eq_multiplicity` and
  `TauCeti.GlobalNumberFields.Modulus.count_normalizedFactors_finitePart`: the exponent is the
  multiplicity of the prime in the finite part, and its number of occurrences in the factorization.
* `TauCeti.GlobalNumberFields.Modulus.exists_exponent_eq_and_forall_ne`: the exponent of a modulus
  at one finite place can be changed to any value without changing the rest of the modulus.
* `TauCeti.GlobalNumberFields.Modulus.valued_eq_one_of_valued_sub_one_le`: an element of the
  `v`-adic completion congruent to one at a divisor of the finite part is a unit there.
* `TauCeti.GlobalNumberFields.congruenceSubgroup_le_primeToSubgroup`: an element congruent to one
  is a unit at every prime dividing the finite part.  This is what makes the ray a subgroup of the
  prime-to ideals.
* `TauCeti.GlobalNumberFields.exists_primeToSubgroup_eq_mul`: every fraction prime to `𝔪` is a
  quotient of two algebraic integers prime to `𝔪`.
* `TauCeti.GlobalNumberFields.IsCongrOne.mono` and
  `TauCeti.GlobalNumberFields.congruenceSubgroup_antitone`: congruence to one is antitone in the
  modulus, which is what makes the transition maps between ray class groups run from a larger
  modulus to a smaller one.
* `TauCeti.GlobalNumberFields.isCongrOne_narrowModulus_iff`: congruence to one modulo the modulus
  with unit finite part and every real place is total positivity.
* `TauCeti.GlobalNumberFields.unitsCongruenceSubgroup_narrowModulus`: the units congruent to one
  modulo the narrow modulus are the totally positive integer units.
* `TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_of_dvd_span_singleton`: a divisor of a principal
  ideal whose generator is a unit at the finite part is prime to the modulus.
* `TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_span_singleton_iff`: an integer generates an
  ideal prime to the modulus exactly when it is a unit at the finite part.
* `TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff_sup_eq_top`: being prime to the support is
  comaximality with the finite part.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* S. Lang, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

/-- A **modulus** of a number field `K`: a nonzero integral ideal of `𝓞 K` together with a finite
set of real infinite places.  Complex places never divide a modulus, which is why the infinite part
is a `Finset` of the subtype `{w : InfinitePlace K // w.IsReal}` rather than of all infinite
places. -/
structure Modulus (K : Type*) [Field K] [NumberField K] where
  /-- The finite part of the modulus: a nonzero integral ideal of `𝓞 K`. -/
  finitePart : Ideal (𝓞 K)
  /-- The finite part of a modulus is nonzero. -/
  finitePart_ne_bot : finitePart ≠ ⊥
  /-- The infinite part of the modulus: a finite set of real places of `K`. -/
  infinitePart : Finset {w : InfinitePlace K // w.IsReal}

variable {K : Type*} [Field K] [NumberField K]

namespace Modulus

/-- Two moduli are equal when their finite and infinite parts are equal. -/
@[ext]
theorem ext {m n : Modulus K} (hfinite : m.finitePart = n.finitePart)
    (hinfinite : m.infinitePart = n.infinitePart) : m = n := by
  cases m
  cases n
  simp_all

theorem finitePart_ne_zero (𝔪 : Modulus K) : 𝔪.finitePart ≠ 0 := fun h ↦
  𝔪.finitePart_ne_bot (by rwa [Ideal.zero_eq_bot] at h)

/-- The residue ring of `𝓞 K` modulo the finite part of a modulus is finite, the finite part being
a nonzero ideal. -/
instance finite_quotient_finitePart (𝔪 : Modulus K) : Finite (𝓞 K ⧸ 𝔪.finitePart) :=
  Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot

/-- The finite part of a modulus has nonzero absolute norm. -/
instance neZero_absNorm_finitePart (𝔪 : Modulus K) : NeZero (Ideal.absNorm 𝔪.finitePart) :=
  ⟨Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_bot⟩

/-- **Divisibility of moduli**: `𝔪 ∣ 𝔫` when the finite part of `𝔪` divides that of `𝔫` and the
infinite part of `𝔪` is contained in that of `𝔫`, so that the congruence conditions imposed by
`𝔫` are the stronger ones. -/
instance : Dvd (Modulus K) :=
  ⟨fun 𝔪 𝔫 ↦ 𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart⟩

/-- **Divisibility of moduli is componentwise.**  This is the introduction and elimination rule for
`𝔪 ∣ 𝔫`, so no proof of a divisibility statement, here or downstream, needs the
`Dvd (Modulus K)` instance body. -/
@[simp] theorem dvd_iff {𝔪 𝔫 : Modulus K} :
    𝔪 ∣ 𝔫 ↔ 𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart :=
  Iff.rfl

@[refl]
theorem dvd_refl (𝔪 : Modulus K) : 𝔪 ∣ 𝔪 :=
  dvd_iff.mpr ⟨_root_.dvd_refl _, Finset.Subset.refl _⟩

theorem dvd_trans {𝔪 𝔫 𝔭 : Modulus K} (h₁ : 𝔪 ∣ 𝔫) (h₂ : 𝔫 ∣ 𝔭) : 𝔪 ∣ 𝔭 :=
  dvd_iff.mpr ⟨(dvd_iff.mp h₁).1.trans (dvd_iff.mp h₂).1,
    (dvd_iff.mp h₁).2.trans (dvd_iff.mp h₂).2⟩

/-- Divisibility of moduli is antisymmetric. -/
theorem dvd_antisymm {𝔪 𝔫 : Modulus K} (hm : 𝔪 ∣ 𝔫) (hn : 𝔫 ∣ 𝔪) : 𝔪 = 𝔫 := by
  apply Modulus.ext
  · exact le_antisymm (Ideal.dvd_iff_le.mp (dvd_iff.mp hn).1)
      (Ideal.dvd_iff_le.mp (dvd_iff.mp hm).1)
  · exact Finset.Subset.antisymm (dvd_iff.mp hm).2 (dvd_iff.mp hn).2

/-- **Strict divisibility of moduli is well founded**: there is no infinite sequence of moduli in
which each term is a proper divisor of the previous one.  Along a proper divisor, the absolute norm
of the finite part plus the number of real places strictly decreases.  In particular every nonempty
set of moduli has a member none of whose proper divisors lies in the set. -/
theorem wellFounded_dvd_and_ne : WellFounded fun 𝔪 𝔫 : Modulus K ↦ 𝔪 ∣ 𝔫 ∧ 𝔪 ≠ 𝔫 := by
  refine Subrelation.wf (fun {𝔪 𝔫} h ↦ ?_) (InvImage.wf
    (fun 𝔪 : Modulus K ↦ Ideal.absNorm 𝔪.finitePart + 𝔪.infinitePart.card) wellFounded_lt)
  obtain ⟨⟨⟨L, hL⟩, hinf⟩, hne⟩ := h
  have hnorm : Ideal.absNorm 𝔫.finitePart = Ideal.absNorm 𝔪.finitePart * Ideal.absNorm L := by
    rw [hL, map_mul]
  have h𝔫 : Ideal.absNorm 𝔫.finitePart ≠ 0 := NeZero.ne _
  have hL0 : Ideal.absNorm L ≠ 0 := fun h0 ↦ h𝔫 (by rw [hnorm, h0, mul_zero])
  have h𝔪 : Ideal.absNorm 𝔪.finitePart ≠ 0 := NeZero.ne _
  have hcard := Finset.card_le_card hinf
  have hle : Ideal.absNorm 𝔪.finitePart ≤ Ideal.absNorm 𝔫.finitePart :=
    hnorm ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hL0)
  simp only [InvImage]
  by_contra hlt
  -- Both summands can only grow along divisibility, so if the sum does not grow, neither does.
  have hnorm_eq : Ideal.absNorm 𝔫.finitePart = Ideal.absNorm 𝔪.finitePart := by omega
  rw [hnorm] at hnorm_eq
  refine hne (Modulus.ext ?_ (Finset.eq_of_subset_of_card_le hinf (by omega)))
  rw [hL, Ideal.absNorm_eq_one_iff.mp ((Nat.mul_eq_left h𝔪).mp hnorm_eq), Ideal.mul_top]

/-- The **support** of a modulus: the finite set of height-one primes dividing its finite part. -/
noncomputable def support (𝔪 : Modulus K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors 𝔪.finitePart_ne_zero).toFinset

/-- **Membership in the support is divisibility of the finite part.**  This is the characterizing
theorem of `Modulus.support`; `Modulus.support_one` and `Modulus.support_mono` are derived from
it. -/
@[simp]
theorem mem_support_iff (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ 𝔪.support ↔ v.asIdeal ∣ 𝔪.finitePart :=
  Set.Finite.mem_toFinset _

/-- The support grows with the modulus. -/
theorem support_mono {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) : 𝔪.support ⊆ 𝔫.support := fun v hv ↦
  (mem_support_iff 𝔫 v).mpr (((mem_support_iff 𝔪 v).mp hv).trans (dvd_iff.mp h).1)

/-- The **exponent** of a finite place in a modulus: the multiplicity of `v` in the factorization
of the finite part. -/
noncomputable def exponent (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk 𝔪.finitePart).factors

/-- The exponent of a finite place is its multiplicity in the factorization of the finite part. -/
theorem exponent_def (m : Modulus K) (v : HeightOneSpectrum (RingOfIntegers K)) :
    m.exponent v = (Associates.mk v.asIdeal).count (Associates.mk m.finitePart).factors := by
  rw [exponent]

/-- A prime lies in the support of a modulus exactly when it occurs in the finite part with a
positive exponent. -/
theorem mem_support_iff_exponent_ne_zero (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ 𝔪.support ↔ 𝔪.exponent v ≠ 0 := by
  rw [mem_support_iff, exponent,
    Associates.count_ne_zero_iff_dvd 𝔪.finitePart_ne_zero v.irreducible]

theorem exponent_pos_of_mem_support {𝔪 : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ 𝔪.support) : 0 < 𝔪.exponent v :=
  Nat.pos_of_ne_zero ((mem_support_iff_exponent_ne_zero 𝔪 v).mp hv)

/-- A prime outside the support of a modulus has exponent `0`. -/
theorem exponent_eq_zero_of_notMem_support {𝔪 : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ 𝔪.support) : 𝔪.exponent v = 0 :=
  not_ne_iff.mp fun h ↦ hv ((mem_support_iff_exponent_ne_zero 𝔪 v).mpr h)

/-- **The exponent is the exact multiplicity of the prime in the finite part**: `v ^ n` divides the
finite part exactly when `n` is at most the exponent of `v`. -/
theorem pow_dvd_finitePart_iff_le_exponent (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ} : v.asIdeal ^ n ∣ 𝔪.finitePart ↔ n ≤ 𝔪.exponent v := by
  rw [exponent, le_count_associates_iff_le_pow v 𝔪.finitePart_ne_bot, Ideal.dvd_iff_le]

/-- **The prescribed prime power divides the finite part.**  This is what turns membership in the
finite part into the valuation bound recorded by `IsCongrOne`. -/
theorem pow_exponent_dvd_finitePart (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal ^ 𝔪.exponent v ∣ 𝔪.finitePart :=
  (pow_dvd_finitePart_iff_le_exponent 𝔪 v).mpr le_rfl

/-- **Membership in the finite part is a local condition.**  An algebraic integer lying in the
prime power prescribed by the exponent at every prime dividing the finite part lies in the finite
part itself.  This is the converse direction to `Modulus.pow_exponent_dvd_finitePart`. -/
theorem mem_finitePart_of_forall_mem_pow_exponent (𝔪 : Modulus K) {y : 𝓞 K}
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      y ∈ v.asIdeal ^ 𝔪.exponent v) :
    y ∈ 𝔪.finitePart := by
  rw [← Ideal.iInf_maxPowDividing_eq 𝔪.finitePart_ne_zero, Submodule.mem_iInf]
  intro v
  -- `maxPowDividing` is, by definition, the prime power recorded by `exponent`.
  have hmax : v.maxPowDividing 𝔪.finitePart = v.asIdeal ^ 𝔪.exponent v := by
    rw [maxPowDividing, exponent_def, Ideal.count_associates_factors_eq_multiplicity]
  rw [hmax]
  by_cases hv : v.asIdeal ∣ 𝔪.finitePart
  · exact h v hv
  · have hzero : 𝔪.exponent v = 0 := by
      by_contra hne
      exact hv ((mem_support_iff 𝔪 v).mp ((mem_support_iff_exponent_ne_zero 𝔪 v).mpr hne))
    rw [hzero, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

/-- **The exponent is the multiplicity of the prime in the finite part**, in the normalization of
Mathlib's `multiplicity`, which `Ideal.finprod_heightOneSpectrum_pow_multiplicity` uses to recover
an ideal from its prime factors. -/
theorem exponent_eq_multiplicity (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    𝔪.exponent v = multiplicity v.asIdeal 𝔪.finitePart := by
  rw [exponent_def, Ideal.count_associates_factors_eq_multiplicity]

/-- **The exponent counts the prime in the factorization of the finite part**: it is the number of
times `v` occurs in Mathlib's `normalizedFactors` of the finite part. -/
theorem count_normalizedFactors_finitePart (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    (UniqueFactorizationMonoid.normalizedFactors 𝔪.finitePart).count v.asIdeal = 𝔪.exponent v := by
  rw [exponent_eq_multiplicity, Ideal.count_normalizedFactors_eq_multiplicity]

/-- **Changing the exponent at one place.** For a modulus `𝔪`, a finite place `v` and `n : ℕ`,
there is a modulus with the infinite part of `𝔪`, with exponent `n` at `v`, and with the exponents
of `𝔪` at every other finite place. -/
theorem exists_exponent_eq_and_forall_ne (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    ∃ 𝔫 : Modulus K, 𝔫.infinitePart = 𝔪.infinitePart ∧ 𝔫.exponent v = n ∧
      ∀ v' ≠ v, 𝔫.exponent v' = 𝔪.exponent v' := by
  -- Write `𝔪 = v ^ e * J` and replace `v ^ e` by `v ^ n`.
  obtain ⟨J, hJ⟩ := 𝔪.pow_exponent_dvd_finitePart v
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact 𝔪.finitePart_ne_bot (by rw [hJ, Ideal.mul_bot])
  have hv0 : Associates.mk v.asIdeal ≠ 0 := by simpa using v.ne_bot
  let 𝔫 : Modulus K := ⟨v.asIdeal ^ n * J, mul_ne_zero (pow_ne_zero n v.ne_bot) hJ0, 𝔪.infinitePart⟩
  have hcount (k : ℕ) (v' : HeightOneSpectrum (𝓞 K)) :
      (Associates.mk v'.asIdeal).count (Associates.mk (v.asIdeal ^ k * J)).factors =
        k * (Associates.mk v'.asIdeal).count (Associates.mk v.asIdeal).factors +
          (Associates.mk v'.asIdeal).count (Associates.mk J).factors := by
    rw [← Associates.mk_mul_mk, Associates.mk_pow,
      Associates.count_mul (pow_ne_zero _ hv0) (by simpa using hJ0) v'.associates_irreducible,
      Associates.count_pow hv0 v'.associates_irreducible]
  have h𝔪 (v' : HeightOneSpectrum (𝓞 K)) : 𝔪.exponent v' =
      (Associates.mk v'.asIdeal).count (Associates.mk (v.asIdeal ^ 𝔪.exponent v * J)).factors := by
    rw [exponent_def, ← hJ]
  have h𝔫 (v' : HeightOneSpectrum (𝓞 K)) : 𝔫.exponent v' =
      (Associates.mk v'.asIdeal).count (Associates.mk (v.asIdeal ^ n * J)).factors :=
    exponent_def _ _
  refine ⟨𝔫, rfl, ?_, fun v' hv' ↦ ?_⟩
  · have := h𝔪 v
    rw [hcount, Associates.count_self v.associates_irreducible, mul_one] at this
    rw [h𝔫, hcount, Associates.count_self v.associates_irreducible, mul_one]
    omega
  · have hne : Associates.mk v'.asIdeal ≠ Associates.mk v.asIdeal := fun h ↦ hv' <|
      HeightOneSpectrum.ext (associated_iff_eq.1 (Associates.mk_eq_mk_iff_associated.1 h))
    rw [h𝔫, h𝔪, hcount, hcount, Associates.count_eq_zero_of_ne v'.associates_irreducible
      v.associates_irreducible hne, mul_zero, mul_zero]

/-- Exponents grow with the modulus. -/
theorem exponent_mono {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (v : HeightOneSpectrum (𝓞 K)) :
    𝔪.exponent v ≤ 𝔫.exponent v :=
  Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr 𝔫.finitePart_ne_zero)
    (Associates.irreducible_mk.mpr v.irreducible) (Associates.mk_le_mk_of_dvd (dvd_iff.mp h).1)

/-- **A congruent coordinate is a local unit.**  At a prime dividing the finite part of `𝔪` the
prescribed exponent is positive, so an element of the `v`-adic completion congruent to one to that
level has valuation one. -/
theorem valued_eq_one_of_valued_sub_one_le (𝔪 : Modulus K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) {y : v.adicCompletion K}
    (hy : Valued.v (y - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))) :
    Valued.v y = 1 := by
  have h : Valued.v (y - 1) < 1 :=
    hy.trans_lt (WithZero.exp_lt_one_iff.mpr (by
      simpa using exponent_pos_of_mem_support ((mem_support_iff 𝔪 v).mpr hv)))
  simpa using Valuation.map_one_add_of_lt Valued.v h

/-- The **trivial modulus**: unit finite part and no real places.  It imposes no condition, so its
ray class group is the ordinary class group. -/
def one (K : Type*) [Field K] [NumberField K] : Modulus K where
  finitePart := ⊤
  finitePart_ne_bot := top_ne_bot
  infinitePart := ∅

@[simp] theorem one_finitePart : (one K).finitePart = ⊤ := (rfl)

@[simp] theorem one_infinitePart : (one K).infinitePart = ∅ := (rfl)

/-- The trivial modulus has empty support: no height-one prime divides the unit ideal. -/
@[simp] theorem support_one : (one K).support = ∅ := by
  ext v
  rw [mem_support_iff, one_finitePart]
  simpa only [Finset.notMem_empty, iff_false, ← Ideal.one_eq_top] using v.prime.not_dvd_one

/-- Every ideal is coprime to the finite part of the trivial modulus, which is the unit ideal. -/
theorem isCoprime_one_finitePart (I : Ideal (𝓞 K)) : IsCoprime I (one K).finitePart := by
  rw [one_finitePart, ← Ideal.one_eq_top]
  exact isCoprime_one_right

theorem one_dvd (𝔪 : Modulus K) : one K ∣ 𝔪 :=
  dvd_iff.mpr ⟨by rw [one_finitePart, ← Ideal.one_eq_top]; exact _root_.one_dvd _, by simp⟩

/-- The trivial modulus is the only divisor of itself. -/
theorem eq_one_of_dvd_one {𝔪 : Modulus K} (h : 𝔪 ∣ one K) : 𝔪 = one K :=
  dvd_antisymm h (one_dvd 𝔪)

/-- Over a totally complex number field, every modulus has empty infinite part because there are no
real places. -/
@[simp]
theorem infinitePart_eq_empty [IsTotallyComplex K] (𝔪 : Modulus K) :
    𝔪.infinitePart = ∅ := by
  ext w
  exact (not_isReal_of_isTotallyComplex w.val w.property).elim

/-- The modulus of `K` with prescribed nonzero finite part `I` and empty infinite part.
Exposed so `(ofIdeal I hI).finitePart` reduces in dependent carriers `(𝓞 K ⧸ 𝔪.finitePart)ˣ`. -/
@[expose] def ofIdeal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : Modulus K where
  finitePart := I
  finitePart_ne_bot := hI
  infinitePart := ∅

/-- The finite part of `ofIdeal I hI` is `I`. -/
@[simp]
theorem ofIdeal_finitePart (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : (ofIdeal I hI).finitePart = I := (rfl)

/-- The infinite part of `ofIdeal I hI` is empty. -/
@[simp]
theorem ofIdeal_infinitePart (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (ofIdeal I hI).infinitePart = ∅ := (rfl)

/-- The purely finite modulus attached to the unit ideal `⊤` is `Modulus.one K`. -/
@[simp]
theorem ofIdeal_top : ofIdeal (⊤ : Ideal (𝓞 K)) top_ne_bot = one K := by ext <;> simp

/-- Divisibility between purely finite moduli is divisibility of their underlying ideals. -/
theorem ofIdeal_dvd_ofIdeal_iff {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ofIdeal I hI ∣ ofIdeal J hJ ↔ I ∣ J := by simp [dvd_iff]

variable (K) in
/-- The modulus `(n)` of `K` generated by a nonzero natural number `n`, with empty infinite part.
Exposed so `(spanNat K n).finitePart` reduces to `Ideal.span {(n : 𝓞 K)}` in dependent types. -/
@[expose] def spanNat (n : ℕ) [NeZero n] : Modulus K :=
  ofIdeal (Ideal.span {(n : 𝓞 K)}) <| by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact NeZero.ne n

/-- Unfolding lemma for `Modulus.spanNat`. -/
theorem spanNat_def (n : ℕ) [NeZero n] :
    spanNat K n = ofIdeal (Ideal.span {(n : 𝓞 K)}) (by
      rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact NeZero.ne n) := (rfl)

/-- The finite part of `spanNat K n` is the principal ideal `(n)`. -/
@[simp]
theorem spanNat_finitePart (n : ℕ) [NeZero n] :
    (spanNat K n).finitePart = Ideal.span {(n : 𝓞 K)} := (rfl)

/-- For nonzero `p`, the finite part of the modulus `(pⁿ)` is the ideal power `(p)ⁿ`. -/
theorem spanNat_pow_finitePart (p : ℕ) [NeZero p] (n : ℕ) :
    (spanNat K (p ^ n)).finitePart = Ideal.span {(p : 𝓞 K)} ^ n := by
  rw [spanNat_finitePart, Nat.cast_pow, Ideal.span_singleton_pow]

/-- For nonzero `p`, the finite part of the modulus `(pⁿ)` is coprime to every ideal coprime to
`(p)`. -/
theorem _root_.IsCoprime.spanNat_pow_finitePart {p : ℕ} [NeZero p] {I : Ideal (𝓞 K)}
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) I) (n : ℕ) :
    IsCoprime (spanNat K (p ^ n)).finitePart I := by
  rw [Modulus.spanNat_pow_finitePart]
  exact hcop.pow_left

/-- The ideal `(p)` is coprime to the finite part of the modulus `(n)` exactly when the natural
numbers `p` and `n` are coprime. -/
theorem isCoprime_span_natCast_spanNat_finitePart_iff {p n : ℕ} [NeZero n] :
    IsCoprime (Ideal.span {(p : 𝓞 K)}) (spanNat K n).finitePart ↔ p.Coprime n := by
  rw [spanNat_finitePart, Ideal.isCoprime_span_singleton_iff, RingOfIntegers.isCoprime_natCast]

/-- The infinite part of `spanNat K n` is empty. -/
@[simp]
theorem spanNat_infinitePart (n : ℕ) [NeZero n] : (spanNat K n).infinitePart = ∅ := (rfl)

/-- At `n = 1`, `spanNat K 1` is the trivial modulus `Modulus.one K`. -/
@[simp]
theorem spanNat_one : spanNat K 1 = one K := by ext <;> simp

/-- The exponent of a finite place `v` in the modulus `(n)` is the order of `n` at `v`:
`v n = exp (-(spanNat K n).exponent v)`. -/
theorem valuation_natCast_eq_exp_neg_exponent_spanNat (n : ℕ) [NeZero n]
    (v : HeightOneSpectrum (𝓞 K)) :
    v.valuation K (n : K) = WithZero.exp (-((spanNat K n).exponent v : ℤ)) := by
  rw [← map_natCast (algebraMap (𝓞 K) K), v.valuation_of_algebraMap,
    v.intValuation_if_neg (Nat.cast_ne_zero.mpr (NeZero.ne n)), exponent_def, spanNat_finitePart]

/-- Divisibility of natural-number moduli `(m)` and `(n)` in `K` is `m ∣ n`. -/
theorem spanNat_dvd_spanNat_iff {m n : ℕ} [NeZero m] [NeZero n] :
    spanNat K m ∣ spanNat K n ↔ m ∣ n := by
  rw [dvd_iff, spanNat_finitePart, spanNat_finitePart, spanNat_infinitePart, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_span_singleton, NumberField.RingOfIntegers.natCast_dvd_natCast]
  simp

end Modulus

/-- The modulus with unit finite part and **every** real place.  Its ray class group is the narrow
class group. -/
noncomputable def narrowModulus (K : Type*) [Field K] [NumberField K] : Modulus K :=
  { Modulus.one K with
    infinitePart := (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset }

@[simp] theorem narrowModulus_finitePart : (narrowModulus K).finitePart = ⊤ := (rfl)

/-- The finite part `𝓞 K` of the narrow modulus is coprime to every ideal. -/
theorem isCoprime_narrowModulus_finitePart (I : Ideal (𝓞 K)) :
    IsCoprime I (narrowModulus K).finitePart := by
  rw [narrowModulus_finitePart, ← Ideal.one_eq_top]
  exact isCoprime_one_right

@[simp] theorem mem_narrowModulus_infinitePart (w : {w : InfinitePlace K // w.IsReal}) :
    w ∈ (narrowModulus K).infinitePart :=
  (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)

/-- The narrow modulus has the same finite part as the trivial one, hence the same support. -/
@[simp] theorem narrowModulus_support : (narrowModulus K).support = ∅ := by
  refine Eq.trans ?_ Modulus.support_one
  ext v
  rw [Modulus.mem_support_iff, Modulus.mem_support_iff, narrowModulus_finitePart,
    Modulus.one_finitePart]

/-! ### Multiplicative congruence -/

/-- **Multiplicative congruence to one modulo a modulus.**  An element `x` of `Kˣ` satisfies
`IsCongrOne 𝔪 x` when, at every prime `v` dividing the finite part of `𝔪`, the element `x - 1` is
divisible by `v ^ (𝔪.exponent v)` locally — equivalently `v.valuation K (x - 1)` is at most
`exp (-𝔪.exponent v)` — and `x` is positive at every real place selected by the infinite part.

This is a condition on `Kˣ`, not on `K`.  Zero is excluded because it generates no invertible
principal fractional ideal, so it has no ray class to contribute, while it would satisfy the empty
conditions imposed by the trivial modulus.  The condition is also not unqualified membership in
`1 + 𝔪.finitePart`, since `x` need not be an algebraic integer. -/
def IsCongrOne (𝔪 : Modulus K) (x : Kˣ) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))) ∧
    ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K)

theorem isCongrOne_iff {𝔪 : Modulus K} {x : Kˣ} :
    IsCongrOne 𝔪 x ↔
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
          v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))) ∧
        ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K) :=
  Iff.rfl

/-- Multiplicative congruence is the finite ideal congruence together with the selected
real-place positivity conditions. -/
theorem isCongrOne_iff_mem_congruenceSubgroup_and_pos {𝔪 : Modulus K} {x : Kˣ} :
    IsCongrOne 𝔪 x ↔
      x ∈ Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot ∧
        ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K) := by
  simp only [isCongrOne_iff, Ideal.mem_congruenceSubgroup_iff, Modulus.exponent_def]

namespace IsCongrOne

variable {𝔪 : Modulus K} {x : Kˣ}

theorem valuation_sub_one_le (hx : IsCongrOne 𝔪 x) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) :
    v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) := hx.1 v hv

theorem pos (hx : IsCongrOne 𝔪 x) {w : {w : InfinitePlace K // w.IsReal}}
    (hw : w ∈ 𝔪.infinitePart) : 0 < InfinitePlace.embedding_of_isReal w.property (x : K)
        := hx.2 w hw

/-- An element congruent to one modulo `𝔪` has `v`-adic valuation strictly less than one at
`x - 1`, for every prime `v` dividing the finite part: the exponent there is positive. -/
theorem valuation_sub_one_lt_one (hx : IsCongrOne 𝔪 x) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) : v.valuation K ((x : K) - 1) < 1 := by
  refine lt_of_le_of_lt (hx.valuation_sub_one_le hv) ?_
  have hpos : 0 < 𝔪.exponent v :=
    Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff 𝔪 v).mpr hv)
  exact WithZero.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (Int.natCast_pos.mpr hpos))

/-- **An element congruent to one is a unit at the primes dividing the finite part.** -/
theorem valuation_eq_one (hx : IsCongrOne 𝔪 x) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) : v.valuation K (x : K) = 1 := by
  exact Ideal.valuation_eq_one_of_mem_congruenceSubgroup
    (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hx).1 hv

/-- **Congruence is antitone in the modulus.**  An element congruent to one modulo the larger
modulus `𝔫` is congruent to one modulo every divisor `𝔪` of `𝔫`: the exponents can only have
shrunk and fewer real places are constrained. -/
theorem mono {𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (hx : IsCongrOne 𝔫 x) : IsCongrOne 𝔪 x := by
  rw [isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx ⊢
  exact ⟨Ideal.congruenceSubgroup_antitone (Modulus.dvd_iff.mp h).1 hx.1,
    fun w hw ↦ hx.2 w ((Modulus.dvd_iff.mp h).2 hw)⟩

end IsCongrOne

/-- The subgroup of `Kˣ` of elements congruent to one modulo `𝔪`.  The ray of principal ideals is
generated by its image in the fractional ideals. -/
def congruenceSubgroup (𝔪 : Modulus K) : Subgroup Kˣ where
  carrier := {x | IsCongrOne 𝔪 x}
  one_mem' := by
    refine ⟨fun v _ ↦ ?_, fun w _ ↦ ?_⟩
    · simp
    · simp
  mul_mem' := by
    rintro x y hx hy
    simp only [Set.mem_ofPred_eq, isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx hy ⊢
    refine ⟨mul_mem hx.1 hy.1, fun w hw ↦ ?_⟩
    simpa only [Units.val_mul, map_mul] using mul_pos (hx.2 w hw) (hy.2 w hw)
  inv_mem' := by
    rintro x hx
    simp only [Set.mem_ofPred_eq, isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx ⊢
    refine ⟨inv_mem hx.1, fun w hw ↦ ?_⟩
    simpa only [Units.val_inv_eq_inv_val, map_inv₀] using inv_pos.mpr (hx.2 w hw)

@[simp] theorem mem_congruenceSubgroup {𝔪 : Modulus K} {x : Kˣ} :
    x ∈ congruenceSubgroup 𝔪 ↔ IsCongrOne 𝔪 x := Iff.rfl

/-- **The congruence subgroups decrease as the modulus grows.** -/
theorem congruenceSubgroup_antitone {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) :
    congruenceSubgroup 𝔫 ≤ congruenceSubgroup 𝔪 :=
  fun _ hx ↦ mem_congruenceSubgroup.mpr (IsCongrOne.mono h (mem_congruenceSubgroup.mp hx))

/-- The subgroup of `Kˣ` of elements that are units at every prime dividing the finite part of the
modulus.  This is the domain of reduction to the residue units. -/
noncomputable abbrev primeToSubgroup (𝔪 : Modulus K) : Subgroup Kˣ :=
  (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.unit K

@[simp↓] theorem mem_primeToSubgroup {𝔪 : Modulus K} {x : Kˣ} :
    x ∈ primeToSubgroup 𝔪 ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart → v.valuation K (x : K) = 1 := by
  -- Mathlib has no S-unit membership lemma; unfold the defining valuation condition.
  change (∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ,
    v.valuation K (x : K) = 1) ↔ _
  simp only [Set.mem_compl_iff, Finset.mem_coe,
    not_not, Modulus.mem_support_iff]

/-- A larger finite part has a smaller prime-to subgroup.  This is the carrier map used when
changing the finite part in a reduction statement. -/
theorem primeToSubgroup_le_of_dvd {𝔪 𝔫 : Modulus K} (h : 𝔪.finitePart ∣ 𝔫.finitePart) :
    primeToSubgroup 𝔫 ≤ primeToSubgroup 𝔪 := by
  intro x hx
  rw [mem_primeToSubgroup] at hx
  rw [mem_primeToSubgroup]
  intro v hv
  exact hx v (hv.trans h)

/-- **Congruence to one implies being a unit at the finite part.**  This inclusion is what makes
the principal ideal of an element congruent to one prime to the modulus. -/
theorem congruenceSubgroup_le_primeToSubgroup (𝔪 : Modulus K) :
    congruenceSubgroup 𝔪 ≤ primeToSubgroup 𝔪 :=
  fun _ hx ↦ mem_primeToSubgroup.mpr fun v hv ↦ hx.valuation_eq_one (v := v) hv

/-- The units of `𝓞 K` congruent to one modulo `𝔪`.  Its index in `(𝓞 K)ˣ` is the unit correction
in the ray class number formula. -/
def unitsCongruenceSubgroup (𝔪 : Modulus K) : Subgroup (𝓞 K)ˣ :=
  (congruenceSubgroup 𝔪).comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

@[simp] theorem mem_unitsCongruenceSubgroup {𝔪 : Modulus K} {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceSubgroup 𝔪 ↔
      IsCongrOne 𝔪 (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) := Iff.rfl

/-- **The units congruent to one decrease as the modulus grows.** -/
theorem unitsCongruenceSubgroup_antitone {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) :
    unitsCongruenceSubgroup 𝔫 ≤ unitsCongruenceSubgroup 𝔪 :=
  Subgroup.comap_mono (congruenceSubgroup_antitone h)

/-- The roots of unity congruent to one modulo `𝔪`. -/
def unitsCongruenceTorsion (𝔪 : Modulus K) : Subgroup (𝓞 K)ˣ :=
  unitsCongruenceSubgroup 𝔪 ⊓ NumberField.Units.torsion K

/-- The congruence torsion subgroup is the intersection of the congruence units and the roots of
unity. -/
theorem unitsCongruenceTorsion_def (𝔪 : Modulus K) :
    unitsCongruenceTorsion 𝔪 = unitsCongruenceSubgroup 𝔪 ⊓ NumberField.Units.torsion K := (rfl)

/-- A unit belongs to `unitsCongruenceTorsion 𝔪` if it is congruent to one modulo `𝔪` and
is a root of unity. -/
@[simp]
theorem mem_unitsCongruenceTorsion {𝔪 : Modulus K} {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceTorsion 𝔪 ↔
      u ∈ unitsCongruenceSubgroup 𝔪 ∧ u ∈ NumberField.Units.torsion K :=
  Iff.rfl

/-- Congruence roots of unity form a subgroup of all roots of unity. -/
theorem unitsCongruenceTorsion_le_torsion (𝔪 : Modulus K) :
    unitsCongruenceTorsion 𝔪 ≤ NumberField.Units.torsion K := by
  rw [unitsCongruenceTorsion_def]
  exact inf_le_right

/-- Congruence roots of unity form a subgroup of the congruence units. -/
theorem unitsCongruenceTorsion_le_unitsCongruenceSubgroup (𝔪 : Modulus K) :
    unitsCongruenceTorsion 𝔪 ≤ unitsCongruenceSubgroup 𝔪 := by
  rw [unitsCongruenceTorsion_def]
  exact inf_le_left

/-- `unitsCongruenceTorsion 𝔪` is finite, being a subgroup of the roots of unity. -/
instance (𝔪 : Modulus K) : Finite (unitsCongruenceTorsion 𝔪) :=
  Finite.of_injective _ (Subgroup.inclusion_injective (unitsCongruenceTorsion_le_torsion 𝔪))

/-- The image of an integer unit is a unit at every finite place, hence lies in
`primeToSubgroup 𝔪`. -/
theorem unitsMap_mem_primeToSubgroup (𝔪 : Modulus K) (u : (𝓞 K)ˣ) :
    Units.map (algebraMap (𝓞 K) K).toMonoidHom u ∈ primeToSubgroup 𝔪 := by
  refine mem_primeToSubgroup.mpr fun v _ ↦ ?_
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, valuation_of_algebraMap]
  refine intValuation_eq_one_iff.mpr fun hu ↦ v.isPrime.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem _ hu u.isUnit

/-- The inclusion of the integer units into the elements that are units at the finite part.  Its
composition with the residue-and-sign presentation is the unit obstruction in the ray class exact
sequence. -/
noncomputable def unitsToPrimeToSubgroup (𝔪 : Modulus K) :
    (𝓞 K)ˣ →* primeToSubgroup 𝔪 :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K).toMonoidHom) _
    (unitsMap_mem_primeToSubgroup 𝔪)

@[simp] theorem coe_unitsToPrimeToSubgroup (𝔪 : Modulus K) (u : (𝓞 K)ˣ) :
    ((unitsToPrimeToSubgroup 𝔪 u : primeToSubgroup 𝔪) : Kˣ) =
      Units.map (algebraMap (𝓞 K) K).toMonoidHom u := by
  rw [unitsToPrimeToSubgroup, MonoidHom.codRestrict_apply]

/-- Every element of `primeToSubgroup 𝔪` is a quotient of two algebraic integers in
`primeToSubgroup 𝔪`. -/
theorem exists_primeToSubgroup_eq_mul {𝔪 : Modulus K} (x : primeToSubgroup 𝔪) :
    ∃ (a b : 𝓞 K) (xa xb : primeToSubgroup 𝔪),
      algebraMap (𝓞 K) K a = ((xa : Kˣ) : K) ∧ algebraMap (𝓞 K) K b = ((xb : Kˣ) : K) ∧
        xa = xb * x := by
  have hx : (x : Kˣ) ∈ ({v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔪.finitePart}ᶜ).unit K :=
    fun v hv ↦ mem_primeToSubgroup.mp x.property v (by simpa using hv)
  obtain ⟨a, b, xa, xb, ha, hb, hxeq⟩ := 𝔪.finitePart.exists_unit_eq_mul (K := K) ⟨(x : Kˣ), hx⟩
  have hmem (y : ({v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔪.finitePart}ᶜ).unit K) :
      (y : Kˣ) ∈ primeToSubgroup 𝔪 :=
    mem_primeToSubgroup.mpr fun v hv ↦ y.property v (by simpa using hv)
  exact ⟨a, b, ⟨xa, hmem xa⟩, ⟨xb, hmem xb⟩, ha, hb,
    Subtype.ext (congrArg (Subtype.val :
      ({v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔪.finitePart}ᶜ).unit K → Kˣ) hxeq)⟩

/-- **The trivial modulus imposes no condition.**  Its finite part is the unit ideal, which no
prime divides, and its infinite part is empty. -/
@[simp] theorem isCongrOne_one (x : Kˣ) : IsCongrOne (Modulus.one K) x :=
  ⟨fun v hv ↦ False.elim <| v.prime.not_dvd_one (by
      simpa only [Modulus.one_finitePart, ← Ideal.one_eq_top] using hv),
    fun w hw ↦ absurd hw (by simp)⟩

@[simp] theorem congruenceSubgroup_one : congruenceSubgroup (Modulus.one K) = ⊤ :=
  Subgroup.eq_top_iff' _ |>.mpr fun x ↦ isCongrOne_one x

/-- Every integer unit is congruent to one for the trivial modulus. -/
@[simp] theorem unitsCongruenceSubgroup_one :
    unitsCongruenceSubgroup (Modulus.one K) = ⊤ := by
  rw [unitsCongruenceSubgroup, congruenceSubgroup_one, Subgroup.comap_top]

/-- Every root of unity is congruent to one for the trivial modulus. -/
@[simp] theorem unitsCongruenceTorsion_one :
    unitsCongruenceTorsion (Modulus.one K) = NumberField.Units.torsion K := by
  rw [unitsCongruenceTorsion_def, unitsCongruenceSubgroup_one, top_inf_eq]

/-- **Congruence to one modulo the narrow modulus is total positivity.**  The finite part of
`narrowModulus K` is the unit ideal, so only the sign conditions survive, and they are imposed at
every real place. -/
@[simp] theorem isCongrOne_narrowModulus_iff {x : Kˣ} :
    IsCongrOne (narrowModulus K) x ↔ IsTotallyPositive (x : K) := by
  refine ⟨fun hx ↦ isTotallyPositive_iff.mpr fun w hw ↦ hx.pos (w := ⟨w, hw⟩) (by simp),
    fun hx ↦ ⟨fun v hv ↦ ?_, fun w _ ↦ isTotallyPositive_iff.mp hx w w.property⟩⟩
  exact absurd ((Modulus.mem_support_iff _ v).mpr hv) (by simp)

/-- **The integer units congruent to one modulo the narrow modulus are exactly the totally
positive integer units.** -/
@[simp] theorem unitsCongruenceSubgroup_narrowModulus :
    unitsCongruenceSubgroup (narrowModulus K) = totallyPositiveIntegerUnits := by
  ext u
  rw [mem_unitsCongruenceSubgroup, isCongrOne_narrowModulus_iff,
    mem_totallyPositiveIntegerUnits]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-! ### Ideals prime to a modulus -/

/-- **The group of fractional ideals prime to a modulus**: the invertible fractional ideals whose
multiplicity vanishes at every prime dividing the finite part.  There is one such group, the one
built away from a finite set of primes. -/
noncomputable abbrev idealsPrimeTo (𝔪 : Modulus K) :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  NumberFieldArithmetic.idealsAway K 𝔪.support

/-- Coprimality of a nonzero integral ideal to a modulus: it is prime to the support, that is, to
the finite part.  This is the membership predicate of `integralIdealsPrimeTo`. -/
def Modulus.IsCoprimeTo (𝔪 : Modulus K) (I : Ideal (𝓞 K)) : Prop :=
  Ideal.IsPrimeTo I (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))

theorem Modulus.isCoprimeTo_iff {𝔪 : Modulus K} {I : Ideal (𝓞 K)} :
    𝔪.IsCoprimeTo I ↔ I ≠ ⊥ ∧ ∀ v ∈ 𝔪.support, ¬ v.asIdeal ∣ I := Ideal.isPrimeTo_iff

/-- **A divisor of a principal ideal with a generator prime to the modulus is prime to the
modulus.** -/
theorem Modulus.isCoprimeTo_of_dvd_span_singleton {m : Modulus K} {J : Ideal (𝓞 K)}
    {a : 𝓞 K} {x : Kˣ} (hxa : (x : K) = a) (hx : x ∈ primeToSubgroup m)
    (hdvd : J ∣ Ideal.span {a}) : m.IsCoprimeTo J := by
  have hJ : J ≠ ⊥ := by
    rintro rfl
    obtain ⟨I, hI⟩ := hdvd
    rw [Ideal.bot_mul] at hI
    exact x.ne_zero (by rw [hxa, Ideal.span_singleton_eq_bot.mp hI]; simp)
  refine Modulus.isCoprimeTo_iff.mpr ⟨hJ, fun v hv hvJ ↦ ?_⟩
  have hmem : a ∈ v.asIdeal := Ideal.dvd_span_singleton.mp (hvJ.trans hdvd)
  have hlt : v.valuation K (x : K) < 1 := by
    rw [hxa]
    exact (valuation_lt_one_iff_mem (K := K) v a).mpr hmem
  exact absurd (mem_primeToSubgroup.mp hx v ((Modulus.mem_support_iff m v).mp hv)) hlt.ne

/-- **An integer generates an ideal prime to the modulus exactly when it is a unit at the finite
part**, that is, when it lies in `primeToSubgroup m`. -/
theorem Modulus.isCoprimeTo_span_singleton_iff {m : Modulus K} {a : 𝓞 K} :
    m.IsCoprimeTo (Ideal.span {a}) ↔ ∃ x : primeToSubgroup m, ((x : Kˣ) : K) = a :=
  Ideal.isPrimeTo_span_singleton_iff K

/-- **Being prime to the modulus is comaximality with its finite part.**  A prime dividing both `I`
and the finite part is exactly a prime of the support dividing `I`, and such a prime exists as soon
as `I` and the finite part fail to generate the unit ideal. -/
theorem Modulus.isCoprimeTo_iff_sup_eq_top {𝔪 : Modulus K} {I : Ideal (𝓞 K)} :
    𝔪.IsCoprimeTo I ↔ I ≠ ⊥ ∧ I ⊔ 𝔪.finitePart = ⊤ := by
  rw [isCoprimeTo_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h v hv hdvd ↦ ?_⟩
  · refine Ideal.isCoprime_iff_sup_eq.mp (Ideal.coprime_of_no_prime_ge fun 𝔭 h𝔭I h𝔭m h𝔭 ↦ ?_)
    have h𝔭bot : 𝔭 ≠ ⊥ := fun hbot ↦ 𝔪.finitePart_ne_bot (le_bot_iff.mp (hbot ▸ h𝔭m))
    exact h ⟨𝔭, h𝔭, h𝔭bot⟩ ((mem_support_iff _ _).mpr (Ideal.dvd_iff_le.mpr h𝔭m))
      (Ideal.dvd_iff_le.mpr h𝔭I)
  · refine v.isPrime.ne_top (top_le_iff.mp ?_)
    rw [← h]
    exact sup_le (Ideal.le_of_dvd hdvd) (Ideal.le_of_dvd ((mem_support_iff _ _).mp hv))

/-- **The monoid of nonzero integral ideals prime to a modulus.**  There is one such monoid, the
one built away from a finite set of primes; its membership predicate is `Modulus.IsCoprimeTo`. -/
noncomputable abbrev integralIdealsPrimeTo (𝔪 : Modulus K) : Submonoid (Ideal (𝓞 K)) :=
  NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) 𝔪.support

theorem Modulus.mem_integralIdealsPrimeTo {𝔪 : Modulus K} {I : Ideal (𝓞 K)} :
    I ∈ integralIdealsPrimeTo 𝔪 ↔ 𝔪.IsCoprimeTo I :=
  NumberFieldArithmetic.mem_integralIdealsAway_iff.trans Modulus.isCoprimeTo_iff.symm

/-- A generator of an integral ideal prime to a modulus is nonzero, since such an ideal is. -/
theorem ne_zero_of_coe_eq_span_singleton {𝔪 : Modulus K} {J : integralIdealsPrimeTo 𝔪} {β : 𝓞 K}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {β}) : β ≠ 0 := fun h ↦
  (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J.property)).1
    (by rw [hJ, h, Ideal.span_singleton_eq_bot])

/-- **The integral prime-to monoid is antitone in the modulus**: the support of a divisor `𝔪` of
`𝔫` is contained in that of `𝔫`, so an ideal prime to `𝔫` is prime to `𝔪`. -/
theorem integralIdealsPrimeTo_antitone {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) :
    integralIdealsPrimeTo 𝔫 ≤ integralIdealsPrimeTo 𝔪 := fun _ hI ↦
  Modulus.mem_integralIdealsPrimeTo.mpr <|
    (Modulus.mem_integralIdealsPrimeTo.mp hI).mono
      (Finset.coe_subset.mpr (Modulus.support_mono h))

/-- The inclusion of the integral ideals prime to `𝔫` into those prime to `𝔪`, for a divisor `𝔪`
of `𝔫`.  It is the literal inclusion, matching `NumberFieldArithmetic.idealsAwayInclusion` on the
fractional side. -/
noncomputable def integralIdealsPrimeToInclusion {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) :
    integralIdealsPrimeTo 𝔫 →* integralIdealsPrimeTo 𝔪 :=
  Submonoid.inclusion (integralIdealsPrimeTo_antitone h)

/-- The inclusion between integral prime-to monoids does not change the underlying ideal. -/
@[simp] theorem coe_integralIdealsPrimeToInclusion {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (I : integralIdealsPrimeTo 𝔫) :
    ((integralIdealsPrimeToInclusion h I : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) =
      (I : Ideal (𝓞 K)) := (rfl)

/-- If `(a)` is prime to `𝔪.support`, `b ≠ 0`, and `b - a ∈ 𝔪.finitePart`, then `(b)` is also
prime to `𝔪.support`. -/
theorem isPrimeTo_span_of_sub_mem {𝔪 : Modulus K} {a b : 𝓞 K} (hb0 : b ≠ 0)
    (hsub : b - a ∈ 𝔪.finitePart) (ha : (Ideal.span {a}).IsPrimeTo 𝔪.support) :
    (Ideal.span {b}).IsPrimeTo 𝔪.support := by
  refine Ideal.isPrimeTo_iff.mpr ⟨mt Ideal.span_singleton_eq_bot.mp hb0, fun 𝔭 h𝔭 hdvd ↦ ?_⟩
  have h𝔭m : 𝔪.finitePart ≤ 𝔭.asIdeal := Ideal.dvd_iff_le.mp ((𝔪.mem_support_iff 𝔭).mp h𝔭)
  have hb_mem : b ∈ 𝔭.asIdeal := Ideal.dvd_iff_le.mp hdvd (Ideal.mem_span_singleton_self b)
  have ha_mem : a ∈ 𝔭.asIdeal := by
    simpa only [sub_sub_cancel] using 𝔭.asIdeal.sub_mem hb_mem (h𝔭m hsub)
  exact (Ideal.isPrimeTo_iff.mp ha).2 𝔭 h𝔭 (Ideal.dvd_span_singleton.mpr ha_mem)

/-- For nonzero `a b : 𝓞 K` congruent modulo `𝔪.finitePart`, `(b)` is prime to `𝔪.support` if and
only if `(a)` is. -/
theorem isPrimeTo_span_iff_of_sub_mem {𝔪 : Modulus K} {a b : 𝓞 K} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hsub : b - a ∈ 𝔪.finitePart) :
    (Ideal.span {b}).IsPrimeTo 𝔪.support ↔ (Ideal.span {a}).IsPrimeTo 𝔪.support :=
  ⟨isPrimeTo_span_of_sub_mem ha0 (by simpa only [neg_sub] using 𝔪.finitePart.neg_mem hsub),
    isPrimeTo_span_of_sub_mem hb0 hsub⟩

end TauCeti.GlobalNumberFields
