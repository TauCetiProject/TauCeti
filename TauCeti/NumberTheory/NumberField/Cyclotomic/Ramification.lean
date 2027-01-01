/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Basic
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# The ramified primes of a cyclotomic extension of a number field

Let `M / K` be an `m`-th cyclotomic extension with `K` a number field. The level `m` lies in the
different ideal of `𝓞 M` over `𝓞 K` — equivalently, that different divides `(m)` — so
ramification in `M / K` is confined to the primes above `m`. Read through absolute discriminants,
along the factorisation `|discr M| = 𝔑 𝔡(𝓞 M / 𝓞 K) * |discr K| ^ [M : K]`, the same bound says
that a rational prime dividing `discr M` divides `discr K` or divides `m`: the extension ramifies
only below or at the level.

Neither statement constrains `m` against `K`. In that they differ from the degree identity
`[M : K] = φ m` of `TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank`, which needs `m` coprime
to `discr K` and fails outright when `K` already contains a primitive `m`-th root of unity.

By transitivity of the different, the level times the extended base different is contained in the
absolute different. Thus `m * |discr K|` gives an integer in the absolute different, positive when
`m` is positive. For a cyclotomic extension of an imaginary quadratic field this is the integer
`q₁ * d` used for short-basis estimates in `New.Data.span_isShort_eq_top` in
`grh/src/New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean (revision `72fead1`).

Over `ℚ` the ramification at the level is explicit: in `ℚ(ζ_{p k})` with `p ∤ k` the prime `p`
has ramification index `p - 1`, so `ζ_p - 1` is a uniformizer at every prime above `p`.

## Main results

* `IsCyclotomicExtension.natCast_mem_differentIdeal`: the level `m` lies in the different ideal
  of `𝓞 M` over `𝓞 K`.
* `IsCyclotomicExtension.span_natCast_mul_map_differentIdeal_le`: the level times the extended
  base different is contained in the absolute different.
* `IsCyclotomicExtension.natCast_mul_natAbs_discr_mem_differentIdeal`: the level times the absolute
  base discriminant lies in the absolute different.
* `IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem`: primes above an ideal not
  containing the level are unramified.
* `Ideal.isUnramifiedAt_int_of_isCyclotomicExtension`: a prime away from the cyclotomic level
  is unramified over `ℤ` if its contraction to the base number field is.
* `IsCyclotomicExtension.prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr`: a prime dividing
  `discr M` divides `discr K` or divides `m` — the extension ramifies only below or at the level.
* `IsCyclotomicExtension.Rat.intValuation_sub_one_eq_exp_neg_one`: in `ℚ(ζ_{p k})` with `p ∤ k`,
  a primitive `p`-th root of unity `ζ` has `v(ζ - 1) = 1` at every prime above `p`.
* `IsCyclotomicExtension.Rat.valuation_natCast_eq_exp_neg_one`: in `ℚ(ζ_m)` with `p ∤ m`, `p` is a
  uniformizer at every prime above `p`.
* `IsPrimitiveRoot.exists_coe_eq_sub_inv_and_prime_norm`: in `ℚ(ζ_{p ^ (k + 1)})` with `p` odd,
  `ζ - ζ⁻¹` is an integer whose norm to `ℤ` is prime.

## Implementation notes

`natCast_mem_differentIdeal` reads as a membership rather than as a divisibility of
`Ideal.span {(m : 𝓞 M)}`; `Ideal.span_singleton_le_iff_mem` gives the divisibility form where
that is the one wanted.

`natCast_mem_differentIdeal` and `prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr` ask `M` to be
a number field alongside `K`, because their statements mention `differentIdeal (𝓞 K) (𝓞 M)`
(which needs `IsDedekindDomain (𝓞 M)`) and `NumberField.discr M`. That is no restriction, since a
cyclotomic extension of a number field is one: `IsCyclotomicExtension.numberField {m} K M`, which
`isUnramifiedAt_of_natCast_notMem`, whose statement needs neither, uses to supply the instance
itself.

-/

public section

namespace IsCyclotomicExtension

open NumberField TauCeti in
/-- **The level lies in the different ideal.** For `M / K` an `m`-th cyclotomic extension of
number fields, `m` belongs to the different ideal of `𝓞 M` over `𝓞 K`; equivalently that different
divides `(m)`, so only primes dividing `m` can ramify in `M / K`. -/
theorem natCast_mem_differentIdeal (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M] :
    (m : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M) := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · -- At level `0` the claim reads `0 ∈ differentIdeal`, and every ideal contains `0`.
    simp
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) K M
    (Set.mem_singleton m) (NeZero.ne m)
  -- `M = K(ζ)` is generated over `K` by a root `ζ` of `X ^ m - 1`, so `m · 1` lies in the
  -- different.
  simpa using natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := M) (x := hζ.toInteger)
    (a := (1 : 𝓞 K)) (IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ)
    (by rw [map_one]; exact hζ.toInteger_isPrimitiveRoot.pow_eq_one)

open NumberField in
/-- In a cyclotomic extension of level `n`, multiplying the extended base different
by `n` gives an ideal contained in the absolute different of the extension. -/
theorem span_natCast_mul_map_differentIdeal_le (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (n : ℕ) [IsCyclotomicExtension {n} K E] :
    Ideal.span {(n : 𝓞 E)} * Ideal.map (algebraMap (𝓞 K) (𝓞 E)) (differentIdeal ℤ (𝓞 K)) ≤
      differentIdeal ℤ (𝓞 E) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 E)]
  apply Ideal.mul_mono_left
  rw [Ideal.span_singleton_le_iff_mem]
  exact natCast_mem_differentIdeal K E n

open NumberField in
/-- The product of the level and the absolute value of the base discriminant belongs
to the absolute different of a cyclotomic extension. No coprimality is required. -/
theorem natCast_mul_natAbs_discr_mem_differentIdeal (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (n : ℕ) [IsCyclotomicExtension {n} K E] :
    ((n * (discr K).natAbs : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) := by
  have hbase := (differentIdeal ℤ (𝓞 K)).absNorm_mem
  rw [absNorm_differentIdeal K (𝓞 K)] at hbase
  have h := Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (n : 𝓞 E)))
    (Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 E)) hbase)
  exact span_natCast_mul_map_differentIdeal_le K E n
    (by simpa only [Nat.cast_mul, map_natCast] using h)

open NumberField in
/-- In a cyclotomic extension of level `m`, every prime above an ideal not containing `m`
is unramified. -/
theorem isUnramifiedAt_of_natCast_notMem {K : Type*} [Field K] [NumberField K]
    (F : Type*) [Field F] [Algebra K F] (m : ℕ)
    [IsCyclotomicExtension {m} K F] {p : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∉ p)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver p] : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : NumberField F := IsCyclotomicExtension.numberField {m} K F
  by_contra hQ
  refine hm ((Ideal.mem_of_liesOver Q p _).mpr ?_)
  simpa using Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQ)
    (natCast_mem_differentIdeal K F m)

open NumberField in
/-- **A prime ramifying in a cyclotomic extension either ramifies below or divides the level.**
For `M / K` an `m`-th cyclotomic extension of number fields, a prime dividing `discr M` divides
`discr K` or divides `m`. -/
theorem prime_dvd_natAbs_discr_or_dvd_of_dvd_natAbs_discr (K M : Type*) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M]
    {p : ℕ} (hp : p.Prime) (hpM : p ∣ (NumberField.discr M).natAbs) :
    p ∣ (NumberField.discr K).natAbs ∨ p ∣ m := by
  -- `|discr M|` factors as the norm of `𝔡(𝓞 M / 𝓞 K)` times `|discr K| ^ [M : K]`, so `p`
  -- divides one of those two factors.
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M)] at hpM
  rcases hp.dvd_mul.mp hpM with h | h
  · -- That different contains `m`, so its norm divides `Algebra.norm ℤ (m : 𝓞 M) = m ^ [M : ℚ]`.
    refine Or.inr (hp.dvd_of_dvd_pow (n := Module.finrank ℤ (𝓞 M)) (h.trans ?_))
    have hnorm := Ideal.absNorm_dvd_norm_of_mem (natCast_mem_differentIdeal K M m)
    rwa [Algebra.norm_natCast, ← Nat.cast_pow, Int.natCast_dvd_natCast] at hnorm
  · exact Or.inl (hp.dvd_of_dvd_pow h)

end IsCyclotomicExtension

namespace Ideal

open NumberField

/-- In a cyclotomic extension of level `m`, a prime not containing `m` is unramified over `ℤ`
if its contraction to the base number field is unramified over `ℤ`. -/
theorem isUnramifiedAt_int_of_isCyclotomicExtension {K E : Type*} [Field K] [NumberField K]
    [Field E] [Algebra K E] {m : ℕ} [IsCyclotomicExtension {m} K E]
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Algebra.IsUnramifiedAt ℤ (Q.under (𝓞 K))]
    (hm : (m : 𝓞 E) ∉ Q) : Algebra.IsUnramifiedAt ℤ Q := by
  have hmK : (m : 𝓞 K) ∉ Q.under (𝓞 K) := by
    simpa only [mem_under, map_natCast] using hm
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E m hmK Q
  exact Algebra.IsUnramifiedAt.comp (Q.under (𝓞 K)) Q

end Ideal

namespace IsCyclotomicExtension.Rat

open IsDedekindDomain Ideal NumberField

/-- **`ζ - 1` is a uniformizer above `p`.** Let `L` be the `p k`-th cyclotomic field with `p`
prime and `p ∤ k`. At every prime `w` of `L` above `p`, a primitive `p`-th root of unity `ζ`
satisfies `v_w(ζ - 1) = 1`, because `p` has ramification index `p - 1` in `L`. -/
theorem intValuation_sub_one_eq_exp_neg_one {L : Type*} [Field L] [NumberField L] {p k : ℕ}
    [Fact p.Prime] [IsCyclotomicExtension {p * k} ℚ L] (hpk : ¬ p ∣ k)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (span {(p : ℤ)})] {ζ : 𝓞 L}
    (hζ : IsPrimitiveRoot ζ p) : w.intValuation (ζ - 1) = WithZero.exp (-1) := by
  have hp := (Fact.out : p.Prime)
  have he : w.asIdeal.ramificationIdx ℤ = p - 1 := by
    have := ramificationIdx_eq (p * k) L w.asIdeal (k := 0) (by rw [zero_add, pow_one]) hpk
    rwa [pow_zero, one_mul] at this
  -- `v(p) = exp(-(p - 1))` and `v(p) = v(ζ - 1) ^ (p - 1)`.
  have h := w.intValuation_natCast_eq_exp_neg_ramificationIdx (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [he, hζ.valuation_natCast_eq_valuation_sub_one_pow w.intValuation
    w.intValuation_le_one] at h
  refine (pow_left_inj₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 (h.trans ?_)
  rw [← WithZero.exp_nsmul, smul_neg, nsmul_one]

/-- **A prime `p ∤ m` is a uniformizer above `p`** in the `m`-th cyclotomic field `L`: at every
prime `w` of `L` above `p`, `p` has valuation `exp (-1)`, because `p` is unramified in `L`. -/
theorem valuation_natCast_eq_exp_neg_one {L : Type*} [Field L] [NumberField L] {m p : ℕ}
    [Fact p.Prime] [IsCyclotomicExtension {m} ℚ L] (hm : ¬ p ∣ m) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (span {(p : ℤ)})] : w.valuation L (p : L) = WithZero.exp (-1) := by
  have : NeZero m := ⟨fun h ↦ hm (h ▸ dvd_zero p)⟩
  rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap,
    w.intValuation_natCast_eq_exp_neg_ramificationIdx
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    ramificationIdx_eq_of_not_dvd p L w.asIdeal hm, Nat.cast_one]

end IsCyclotomicExtension.Rat

namespace IsPrimitiveRoot

open NumberField

variable {K : Type*} [Field K] [NumberField K] {p k : ℕ} [Fact p.Prime]
  [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}

/-- For a primitive `p ^ (k + 1)`-th root of unity `ζ` with `p` odd, `ζ - ζ⁻¹ = ζ⁻¹ (ζ ^ 2 - 1)` is
an integer whose norm to `ℤ` is prime. -/
theorem exists_coe_eq_sub_inv_and_prime_norm (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (hp : p ≠ 2) :
    ∃ x : 𝓞 K, (x : K) = ζ - ζ⁻¹ ∧ Prime (Algebra.norm ℤ x) := by
  have hcop : Nat.Coprime 2 (p ^ (k + 1)) := Nat.Coprime.pow_right _
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hp.symm)
  have hζ2 := hζ.pow_of_coprime 2 hcop
  have hu : IsUnit hζ.toInteger := hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne _)
  refine ⟨(hu.unit⁻¹ : (𝓞 K)ˣ) * (hζ2.toInteger - 1), ?_, ?_⟩
  · have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
    simp only [map_mul, map_units_inv, IsUnit.unit_spec, hζ.coe_toInteger, map_sub,
      hζ2.coe_toInteger, map_one]
    field_simp
  · rw [map_mul, hζ2.norm_toInteger_sub_one_of_prime_ne_two hp]
    exact (associated_unit_mul_left _ _ ((hu.unit⁻¹).isUnit.map _)).prime_iff.mpr
      (Nat.prime_iff_prime_int.mp Fact.out)

end IsPrimitiveRoot
