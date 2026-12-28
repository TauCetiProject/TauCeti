/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Nat

/-!
# Integer valuations

The `p`-adic valuation of integers satisfies the ultrametric inequality
`min (v_p a) (v_p b) ≤ v_p (a + b)` (`padicValInt.min_le_padicValInt_add`), and multiplying by an
integer prime to `p` does not change the valuation at `p`. When a finite product is a perfect
power and a prime divides only the factors with indices in a subset, the exponent divides the
valuation of the product of those factors; in particular, when it divides only one factor, the
exponent divides the valuation of that factor.
An integer `k` with `k.natAbs < p` has `p`-adic valuation zero
(`TauCeti.padicValInt_eq_zero_of_natAbs_lt`), and for `k.natAbs ≤ H` the valuation
`padicValInt p k` is at most the number of `i < Nat.log p H` with `p ^ (i + 1) ∣ k`
(`TauCeti.padicValInt_le_card_filter_pow_dvd`). A nonzero integer is, in absolute value, the
product of the powers `p ^ padicValInt p d` over its prime factors
(`TauCeti.prod_primeFactors_pow_padicValInt`). A nonzero multiple of `p ≠ 1` has positive valuation
(`TauCeti.one_le_padicValInt_of_dvd`), and the valuation is `v` as soon as `p ^ v` divides the
integer and `p ^ (v + 1)` does not (`TauCeti.padicValInt_eq_of_dvd_of_not_dvd`).

## Provenance

`TauCeti.padicValInt_eq_zero_of_natAbs_lt` and `TauCeti.padicValInt_le_card_filter_pow_dvd`
isolate steps of the arguments for `New.Lift.noMultipleNear_of_add_lt`
(`grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean`) and
`New.Lift.sum_padicValInt_Icc_le` (`grh/src/New/Congruences/Lifting/SidePoints.lean`) in
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to arbitrary `p : ℕ`.
-/

public section

/-- The minimum of the `p`-adic valuations of two integers is at most the valuation of their
sum. This is the integer version of `padicValRat.min_le_padicValRat_add`. -/
theorem padicValInt.min_le_padicValInt_add {p : ℕ} [Fact p.Prime] {a b : ℤ} (hab : a + b ≠ 0) :
    min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a + b) := by
  have h := padicValRat.min_le_padicValRat_add (p := p) (q := a) (r := b) (by exact_mod_cast hab)
  rwa [← Int.cast_add, padicValRat.of_int, padicValRat.of_int, padicValRat.of_int,
    ← Nat.cast_min, Nat.cast_le] at h

/-- Multiplying by an integer prime to `p` does not change the valuation at `p`. -/
theorem padicValInt.mul_of_not_dvd_left {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    padicValInt p (a * b) = padicValInt p b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
    rw [padicValInt.mul ha0 hb, padicValInt.eq_zero_of_not_dvd ha, zero_add]

/-- If the factors of a perfect-power product that a prime divides all have indices in `t`, the
valuation at that prime of the product over `t` is divisible by the exponent. -/
theorem Finset.dvd_padicValInt_prod_of_prod_eq_pow {ι : Type*} {s t : Finset ι}
    {f : ι → ℤ} {y : ℤ} {ℓ q : ℕ} (ht : t ⊆ s) (hp : q.Prime)
    (hprod : ∏ j ∈ s, f j = y ^ ℓ) (hq : ∀ j ∈ s, (q : ℤ) ∣ f j → j ∈ t) :
    ℓ ∣ padicValInt q (∏ j ∈ t, f j) := by
  have hp' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- the factors outside `t` contribute nothing to the multiplicity of `q`
  have hval := congrArg (emultiplicity (q : ℤ)) hprod
  rw [Finset.emultiplicity_prod hp', ← Finset.sum_subset ht fun j hj hjt ↦
    emultiplicity_eq_zero.mpr fun hqj ↦ hjt (hq j hj hqj), ← Finset.emultiplicity_prod hp'] at hval
  rw [padicValInt.of_ne_one_ne_zero, multiplicity_eq_of_emultiplicity_eq hval, multiplicity_pow hp']
  exact dvd_mul_right ..

/-- If only the factor at `i` can contribute to the valuation at a prime, that factor's
valuation is divisible by the exponent of the perfect-power product. -/
theorem Finset.dvd_padicValInt_of_prod_eq_pow {ι : Type*} {s : Finset ι} {i : ι}
    {f : ι → ℤ} {y : ℤ} {ℓ q : ℕ} (hi : i ∈ s) (hp : q.Prime)
    (hprod : ∏ j ∈ s, f j = y ^ ℓ)
    (huniq : (q : ℤ) ∣ f i → ∀ j ∈ s, (q : ℤ) ∣ f j → j = i) :
    ℓ ∣ padicValInt q (f i) := by
  by_cases hqi : (q : ℤ) ∣ f i
  · simpa using Finset.dvd_padicValInt_prod_of_prod_eq_pow (Finset.singleton_subset_iff.2 hi) hp
      hprod fun j hj hqj ↦ Finset.mem_singleton.2 (huniq hqi j hj hqj)
  · rw [padicValInt.eq_zero_of_not_dvd hqi]
    exact dvd_zero _

namespace TauCeti

/-- If `p ≠ 1` divides a nonzero integer `a`, then `1 ≤ padicValInt p a`. -/
theorem one_le_padicValInt_of_dvd {p : ℕ} (hp : p ≠ 1) {a : ℤ} (ha : a ≠ 0) (h : (p : ℤ) ∣ a) :
    1 ≤ padicValInt p a :=
  ((padicValInt_dvd_iff_of_ne_one hp 1 a).1 (by rwa [pow_one])).resolve_left ha

/-- If `p ^ v` divides an integer `a` and `p ^ (v + 1)` does not, then `padicValInt p a = v`. -/
theorem padicValInt_eq_of_dvd_of_not_dvd {p v : ℕ} {a : ℤ} (h : (p : ℤ) ^ v ∣ a)
    (h' : ¬ (p : ℤ) ^ (v + 1) ∣ a) : padicValInt p a = v :=
  padicValInt.of_ne_one_ne_zero.trans (multiplicity_eq_of_dvd_of_not_dvd h h')

/-- If `k.natAbs < p`, then `padicValInt p k = 0`. -/
theorem padicValInt_eq_zero_of_natAbs_lt {p : ℕ} {k : ℤ} (hk : k.natAbs < p) :
    padicValInt p k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact padicValInt.eq_zero_of_not_dvd fun hdvd ↦
      hk0 (Int.eq_zero_of_abs_lt_dvd hdvd (by rwa [← Int.natCast_natAbs, Nat.cast_lt]))

open Finset in
/-- For any `p : ℕ` and integer `k` with `k.natAbs ≤ H`, `padicValInt p k` is at most the number of
`i < p.log H` such that `p ^ (i + 1) ∣ k`. -/
theorem padicValInt_le_card_filter_pow_dvd {p H : ℕ} {k : ℤ} (hk : k.natAbs ≤ H) :
    padicValInt p k ≤ #{i ∈ Finset.range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
  simpa only [padicValInt, Int.natCast_dvd] using multiplicity_le_card_filter_pow_dvd (p := p) hk

/-- At a prime factor `p` of an integer `d`, the valuation `padicValInt p d` is nonzero. -/
theorem padicValInt_ne_zero_of_mem_primeFactors {p : ℕ} {d : ℤ}
    (hp : p ∈ d.natAbs.primeFactors) : padicValInt p d ≠ 0 := by
  obtain ⟨hp, hpd, hd⟩ := Nat.mem_primeFactors.mp hp
  rw [Ne, padicValInt.eq_zero_iff, not_or, not_or, not_not]
  exact ⟨hp.one_lt.ne', Int.natAbs_ne_zero.mp hd, Int.natCast_dvd.mpr hpd⟩

/-- A nonzero integer is, in absolute value, the product of the powers `p ^ padicValInt p d` of
its prime factors. This is the integer version of `Nat.prod_primeFactors_pow_factorization`. -/
theorem prod_primeFactors_pow_padicValInt {d : ℤ} (hd : d ≠ 0) :
    ∏ p ∈ d.natAbs.primeFactors, p ^ padicValInt p d = d.natAbs := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hd)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [padicValInt, Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]

/-- Splitting off one prime `q` from `TauCeti.prod_primeFactors_pow_padicValInt`: a nonzero
integer is, in absolute value, `q ^ padicValInt q d` times the product of the powers
`p ^ padicValInt p d` of its prime factors other than `q`. -/
theorem pow_padicValInt_mul_prod_primeFactors_erase {q : ℕ} (hq : q.Prime) {d : ℤ} (hd : d ≠ 0) :
    q ^ padicValInt q d * ∏ p ∈ d.natAbs.primeFactors.erase q, p ^ padicValInt p d =
      d.natAbs := by
  by_cases hqd : q ∈ d.natAbs.primeFactors
  · rw [Finset.mul_prod_erase _ (fun p ↦ p ^ padicValInt p d) hqd,
      prod_primeFactors_pow_padicValInt hd]
  · have hv : padicValInt q d = 0 := padicValInt.eq_zero_of_not_dvd fun h ↦
      hqd (Nat.mem_primeFactors.mpr ⟨hq, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hd⟩)
    rw [Finset.erase_eq_of_notMem hqd, hv, pow_zero, one_mul, prod_primeFactors_pow_padicValInt hd]

end TauCeti
