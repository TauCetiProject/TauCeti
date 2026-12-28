/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.WeilNumber.Norm
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.RamificationInertia.Basic
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Tate's local invariants of a Weil number

Let `S` be a Dedekind domain, `π : S`, `a` a natural number and `v` a prime of `S` over a rational
prime `p`. Tate's local invariant of `π` at `v`, for the finite field with `p ^ a` elements, is
the rational number `f(v) ord_v(π) / a`, where `f(v)` is the residue degree.

The interpretation as an invariant of an algebra needs `S` to be the ring of integers of `ℚ(π)`. Let
`A` be a simple abelian variety with Frobenius `π` over the field with `p ^ a` elements. The center
of its endomorphism algebra is `ℚ(π)`, and the class of `f(v) ord_v(π) / a` in `ℚ / ℤ` is the
invariant of this algebra at the place `v` of `ℚ(π)`. The local invariants of a central division
algebra over a number field add up to `0` in `ℚ / ℤ`. For `K = ℚ(π)`, the sum formula proved here
verifies this condition for the invariants of `π`, together with `1 / 2` at each real place. No
algebra is constructed in this file. For a larger ring `S` the number is only the ideal-theoretic
expression.

In the general identities, `e(v) f(v)` is the product of the ramification index and the residue
degree over `ℤ` of an ideal `v`, which need not be prime. If `v` is a nonzero prime of the ring of
integers of a number field `K`, this product is the local degree `[K_v : ℚ_p]`.

For example, let `q = p` and `π = √p` in `K = ℚ(√p)`. There is one prime over `p`, with
ramification index `2`, residue degree `1` and `ord_v(π) = 1`, so its invariant is `1`. There are
two real places, and `1 + 2 / 2 = 2` is the number of infinite places.

## Main definitions

* `TauCeti.tateInvariant a π v`: the rational number `f(v) ord_v(π) / a`.

## Main results

* `TauCeti.tateInvariant_mul`: the invariant of a product of two nonzero elements is the sum of
  their invariants.
* `TauCeti.tateInvariant_eq_zero_of_not_prime`: the invariant is `0` at an ideal that is
  not a nonzero prime.
* `TauCeti.tateInvariant_map_ringEquiv`: for an isomorphism `σ` of Dedekind domains, the invariant
  of `σ π` at `σ v` is the invariant of `π` at `v`.
* `TauCeti.tateInvariant_algebraMap`: in an extension `T` of `S`, the invariant of `π` at an ideal
  `w ≠ 0` of `T` over `v` is `e(w ∣ v) f(w ∣ v)` times its invariant at `v`.
* `TauCeti.tateInvariant_eq_mul_div`: if `p ≠ 0` in `S`, then for an ideal `v` over `p` the
  invariant is `e(v) f(v) ord_v(π) / ord_v(p ^ a)`.
* `TauCeti.tateInvariant_pow`: the invariant of `π ^ n` is `n` times the invariant of `π`.
* `TauCeti.tateInvariant_mul_pow`: in the same ring `S` and at the same ideal `v`, replacing `π` and
  `a` by `π ^ n` and `a * n`, for `n ≠ 0`, does not change the number.
* `TauCeti.tateInvariant_add_tateInvariant_map`: if `π * σ π = p ^ a` for an automorphism `σ`
  of `S`, `a ≠ 0` and `p ≠ 0` in `S`, then for an ideal `v` over `p` the invariants at `v` and `σ v`
  add up to `e(v) f(v)`.
* `TauCeti.tateInvariant_eq_zero_of_dvd_pow`: if `π` divides a power of an element `x`, the
  invariant vanishes at the ideals that do not contain `x`.
* `TauCeti.IsWeilNumber.sum_tateInvariant`: for a number field `K` and an algebraic integer `π`
  that is a Weil `p ^ a`-number of weight `n`, for a prime number `p` and a natural number `n`, the
  invariants at the primes over `p` add up to `n [K : ℚ] / 2`.
* `TauCeti.IsWeilNumber.sum_tateInvariant_add_nrRealPlaces_div_two`: for weight `1`, adding `1 / 2`
  for each real place gives the number of infinite places of `K`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki, exposé 352 (1968/69), Théorème 1.
* W. C. Waterhouse and J. S. Milne, *Abelian varieties over finite fields* (1971), Part II.
-/

public section

open Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid

namespace TauCeti

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {p a : ℕ} {π : S} {v : Ideal S}

open scoped Classical in
/-- Tate's local invariant `f(v) ord_v(π) / a` of `π` at the prime ideal `v`, for a finite field
with `p ^ a` elements. Here `f(v)` is the residue degree of `v` over `ℤ` and `ord_v(π)` is the
number of times that `v` occurs in the prime factorization of the ideal `(π)`. The value is `0` if
`π = 0`, if `a = 0` or if `v` is not a nonzero prime ideal. -/
noncomputable def tateInvariant (a : ℕ) (π : S) (v : Ideal S) : ℚ :=
  v.inertiaDeg ℤ * (normalizedFactors (span {π})).count v / a

open scoped Classical in
/-- The formula `f(v) ord_v(π) / a` for Tate's invariant. -/
theorem tateInvariant_def [DecidableEq (Ideal S)] (a : ℕ) (π : S) (v : Ideal S) :
    tateInvariant a π v =
      v.inertiaDeg ℤ * (normalizedFactors (span {π})).count v / a := by
  unfold tateInvariant
  congr

/-- Tate's invariant is `0` for `a = 0`. -/
@[simp]
theorem tateInvariant_zero_left (π : S) (v : Ideal S) : tateInvariant 0 π v = 0 := by
  classical
  simp [tateInvariant_def]

/-- Tate's invariant is `0` at an ideal that is not a nonzero prime ideal. -/
theorem tateInvariant_eq_zero_of_not_prime (hv : ¬ Prime v) (a : ℕ) (π : S) :
    tateInvariant a π v = 0 := by
  classical
  rw [tateInvariant_def, Multiset.count_eq_zero_of_notMem (mt (prime_of_normalized_factor v) hv)]
  simp

/-- Tate's invariant is `0` at the zero ideal. -/
@[simp]
theorem tateInvariant_bot (a : ℕ) (π : S) : tateInvariant a π ⊥ = 0 :=
  tateInvariant_eq_zero_of_not_prime (fun h ↦ h.ne_zero Ideal.zero_eq_bot.symm) a π

/-- Tate's invariant is `0` at the unit ideal. -/
@[simp]
theorem tateInvariant_top (a : ℕ) (π : S) : tateInvariant a π ⊤ = 0 :=
  tateInvariant_eq_zero_of_not_prime
    (fun h ↦ h.not_isUnit (by rw [← one_eq_top]; exact isUnit_one)) a π

/-- Tate's invariant of `0` is `0`. -/
@[simp]
theorem tateInvariant_zero (a : ℕ) (v : Ideal S) : tateInvariant a (0 : S) v = 0 := by
  classical
  have h : span {(0 : S)} = 0 := (span_singleton_eq_bot.2 rfl).trans Ideal.zero_eq_bot.symm
  rw [tateInvariant_def, h, normalizedFactors_zero, Multiset.count_zero]
  simp

/-- Tate's invariant of `1` is `0`. -/
@[simp]
theorem tateInvariant_one (a : ℕ) (v : Ideal S) : tateInvariant a (1 : S) v = 0 := by
  classical
  simp [tateInvariant_def, ← one_eq_top]

/-- Tate's invariant of a product of two nonzero elements is the sum of their invariants. -/
theorem tateInvariant_mul {ρ : S} (hπ : π ≠ 0) (hρ : ρ ≠ 0) (a : ℕ) (v : Ideal S) :
    tateInvariant a (π * ρ) v = tateInvariant a π v + tateInvariant a ρ v := by
  classical
  rw [tateInvariant_def, tateInvariant_def, tateInvariant_def, ← span_singleton_mul_span_singleton,
    normalizedFactors_mul (by simpa using hπ) (by simpa using hρ), Multiset.count_add]
  push_cast
  ring

/-- Tate's invariant of `π ^ n` is `n` times that of `π`, for the same `a`. -/
@[simp]
theorem tateInvariant_pow (a : ℕ) (π : S) (v : Ideal S) (n : ℕ) :
    tateInvariant a (π ^ n) v = n * tateInvariant a π v := by
  classical
  rw [tateInvariant_def, tateInvariant_def, ← span_singleton_pow, normalizedFactors_pow,
    Multiset.count_nsmul]
  push_cast
  ring

/-- In a fixed ring `S` and at a fixed ideal `v`, replacing `π` by `π ^ n` and `a` by `a * n`, for
`n ≠ 0`, does not change the number `f(v) ord_v(π) / a`. This does not compare endomorphism
algebras over the extension of degree `n` of the finite field: the center `ℚ(π ^ n)` of the new
algebra can be smaller than `ℚ(π)`, and then its places are different. -/
theorem tateInvariant_mul_pow {n : ℕ} (hn : n ≠ 0) (a : ℕ) (π : S) (v : Ideal S) :
    tateInvariant (a * n) (π ^ n) v = tateInvariant a π v := by
  classical
  rw [tateInvariant_pow, tateInvariant_def, tateInvariant_def, Nat.cast_mul]
  field_simp

/-- If `π` divides a power of `x`, then Tate's invariant of `π` vanishes at every ideal that
does not contain `x`. -/
theorem tateInvariant_eq_zero_of_dvd_pow {x : S} {n : ℕ} (hπ : π ∣ x ^ n) (hv : x ∉ v)
    (a : ℕ) : tateInvariant a π v = 0 := by
  classical
  have hcount : (normalizedFactors (span {π})).count v = 0 := by
    refine Multiset.count_eq_zero.2 fun h ↦ hv ?_
    have hπv : π ∈ v := le_of_dvd (dvd_of_mem_normalizedFactors h) (mem_span_singleton_self π)
    exact (isPrime_of_prime (prime_of_normalized_factor v h)).mem_of_pow_mem n
      (v.mem_of_dvd hπ hπv)
  simp [tateInvariant_def, hcount]

/-- For an isomorphism `σ` of Dedekind domains, Tate's invariant of `σ π` at `σ v` is that of `π`
at `v`. -/
@[simp]
theorem tateInvariant_map_ringEquiv {T : Type*} [CommRing T] [IsDedekindDomain T] (σ : S ≃+* T)
    (a : ℕ) (π : S) (v : Ideal S) :
    tateInvariant a (σ π) (v.map σ) = tateInvariant a π v := by
  classical
  have hcount : (normalizedFactors (span {σ π})).count (v.map (σ : S →+* T)) =
      (normalizedFactors (span {π})).count v := by
    rw [← count_normalizedFactors_map_of_ringEquiv σ v, map_span, Set.image_singleton,
      RingHom.coe_coe]
  have hσ : (σ.toIntAlgEquiv : S →+* T) = σ := RingHom.ext fun x ↦ by simp
  have hdeg : (v.map (σ : S →+* T)).inertiaDeg ℤ = v.inertiaDeg ℤ := by
    rw [← hσ, inertiaDeg_map_algEquiv]
  rw [tateInvariant_def, tateInvariant_def, hcount, hdeg]

/-- **Tate's invariant in an extension.** Let `T` be a Dedekind domain over `S` and `w` a nonzero
ideal of `T` over an ideal `v` of `S`. Tate's invariant of the image of `π` at `w` is the product
`e(w ∣ v) f(w ∣ v)` of the relative ramification index and residue degree, times the invariant of
`π` at `v`. For an extension of number fields, `e(w ∣ v) f(w ∣ v)` is the local degree
`[L_w : K_v]`. -/
theorem tateInvariant_algebraMap {T : Type*} [CommRing T] [IsDedekindDomain T] [Algebra S T]
    (a : ℕ) (π : S) {w : Ideal T} (hw : w ≠ ⊥) [w.LiesOver v] :
    tateInvariant a (algebraMap S T π) w =
      (w.ramificationIdx S * w.inertiaDeg S : ℕ) * tateInvariant a π v := by
  classical
  by_cases hwp : w.IsPrime
  swap
  · rw [tateInvariant_eq_zero_of_not_prime (fun h ↦ hwp (isPrime_of_prime h)),
      ramificationIdx_of_not_isPrime w S hwp]
    simp
  have : v.IsPrime := isPrime_of_liesOver w v
  have hcount : (normalizedFactors (span {algebraMap S T π})).count w =
      w.ramificationIdx S * (normalizedFactors (span {π})).count v := by
    rw [Ideal.count_normalizedFactors_eq_multiplicity,
      Ideal.count_normalizedFactors_eq_multiplicity, ← Set.image_singleton, ← map_span,
      IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul v w hw]
  rw [tateInvariant_def, tateInvariant_def, hcount, inertiaDeg_tower (R := ℤ) v w]
  push_cast
  ring

section LiesOver

variable [v.LiesOver (span {(p : ℤ)})]

/-- For an ideal `v` over a natural number `p` that is not zero in `S`, Tate's invariant is
`e(v) f(v) ord_v(π) / ord_v(p ^ a)`, with the ramification index `e(v)` and the residue degree
`f(v)` over `ℤ`. -/
theorem tateInvariant_eq_mul_div [DecidableEq (Ideal S)] (hp : (p : S) ≠ 0) (a : ℕ) (π : S) :
    tateInvariant a π v =
      (v.ramificationIdx ℤ * v.inertiaDeg ℤ : ℕ) * (normalizedFactors (span {π})).count v /
        (normalizedFactors (span {(p : S) ^ a})).count v := by
  -- If `v` does not occur in the prime factorization of `(π)`, for example if `v` is not prime,
  -- both sides are `0`.
  by_cases hv : (normalizedFactors (span {π})).count v = 0
  · simp [tateInvariant_def, hv]
  have hprime : v.IsPrime :=
    isPrime_of_prime (prime_of_normalized_factor v (Multiset.count_ne_zero.1 hv))
  have he : v.ramificationIdx ℤ ≠ 0 :=
    (ramificationIdx_pos_of_isDedekindDomain (p := span {(p : ℤ)}) v
      (by simpa [map_span_natCast] using hp)).ne'
  have he' : (v.ramificationIdx ℤ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 he
  rw [tateInvariant_def, ← span_singleton_pow, normalizedFactors_pow, Multiset.count_nsmul,
    ← Ideal.ramificationIdx_eq_count_normalizedFactors_span_natCast v hp]
  push_cast
  field_simp

/-- For `a ≠ 0` and a natural number `p` that is not zero in `S`, Tate's invariant of `p ^ a` at an
ideal `v` over `p` is the product `e(v) f(v)` of the ramification index and the residue degree over
`ℤ`. -/
theorem tateInvariant_natCast_pow (hp : (p : S) ≠ 0) (ha : a ≠ 0) :
    tateInvariant a ((p : S) ^ a) v = (v.ramificationIdx ℤ * v.inertiaDeg ℤ : ℕ) := by
  classical
  have hpow : tateInvariant a ((p : S) ^ a) v = tateInvariant 1 (p : S) v := by
    simpa only [one_mul] using tateInvariant_mul_pow ha 1 (p : S) v
  rw [hpow, tateInvariant_def, Ideal.ramificationIdx_eq_count_normalizedFactors_span_natCast v hp]
  push_cast
  ring

/-- Let `a ≠ 0` and let `p` be a natural number that is not zero in `S`. If `π * σ π = p ^ a` for an
automorphism `σ` of `S`, then Tate's invariants of `π` at an ideal `v` over `p` and at `σ v` add up
to the product `e(v) f(v)` of the ramification index and the residue degree over `ℤ`. -/
theorem tateInvariant_add_tateInvariant_map (hp : (p : S) ≠ 0) (ha : a ≠ 0) (σ : S ≃+* S)
    (h : π * σ π = (p : S) ^ a) :
    tateInvariant a π v + tateInvariant a π (v.map σ) =
      (v.ramificationIdx ℤ * v.inertiaDeg ℤ : ℕ) := by
  classical
  obtain ⟨hπ, hσπ⟩ := mul_ne_zero_iff.1 (h ▸ pow_ne_zero a hp)
  have hσσ : σ (σ π) = π := by
    apply mul_left_cancel₀ hσπ
    rw [← map_mul, h, map_pow, map_natCast, ← h, mul_comm]
  have hmap : tateInvariant a π (v.map σ) = tateInvariant a (σ π) v := by
    simpa only [hσσ] using tateInvariant_map_ringEquiv σ a (σ π) v
  rw [hmap, ← tateInvariant_mul hπ hσπ, h, tateInvariant_natCast_pow hp ha]

/-- Let `a ≠ 0` and let `p` be a natural number that is not zero in `S`. If `π * σ π = p ^ a` and
the automorphism `σ` fixes an ideal `v` over `p`, then Tate's invariant at `v` is half the product
`e(v) f(v)` of the ramification index and the residue degree over `ℤ`. -/
theorem tateInvariant_eq_div_two_of_map_eq (hp : (p : S) ≠ 0) (ha : a ≠ 0) (σ : S ≃+* S)
    (h : π * σ π = (p : S) ^ a) (hv : v.map σ = v) :
    tateInvariant a π v = (v.ramificationIdx ℤ * v.inertiaDeg ℤ : ℕ) / 2 := by
  have := tateInvariant_add_tateInvariant_map (v := v) hp ha σ h
  rw [hv] at this
  linarith

end LiesOver

/-- If the absolute norm of `(π)` is `p ^ c` for a prime number `p`, then Tate's invariants of
`π` at the primes over `p` add up to `c / a`. -/
theorem sum_tateInvariant_of_absNorm_eq_pow [Infinite S] [Module.Finite ℤ S] {c : ℕ}
    (hp : p.Prime) (h : absNorm (span {π}) = p ^ c) (a : ℕ) :
    ∑ v ∈ primesOverFinset (span {(p : ℤ)}) S, tateInvariant a π v = c / a := by
  classical
  simp only [tateInvariant_def, ← Finset.sum_div]
  exact_mod_cast congrArg (fun m : ℕ ↦ (m : ℚ) / a)
    (sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq hp h)

/-- Over `ℤ`, with `π = p` and the field with `p ^ 2` elements, the invariant at `p` is
`1 / 2`. -/
example (hp : p.Prime) :
    ∑ v ∈ primesOverFinset (span {(p : ℤ)}) ℤ, tateInvariant 2 (p : ℤ) v = 1 / 2 := by
  rw [sum_tateInvariant_of_absNorm_eq_pow (c := 1) hp (by simp)]
  norm_num

section NumberField

variable {K : Type*} [Field K] [NumberField K] {π : 𝓞 K}

/-- Let `π` be an algebraic integer of a number field `K` that is a Weil `p ^ a`-number of natural
weight `n`, for a natural number `p`. Then Tate's invariants of `π` vanish at every ideal that does
not contain `p`. -/
theorem IsWeilNumber.tateInvariant_eq_zero {n : ℕ} {v : Ideal (𝓞 K)}
    (hπ : IsWeilNumber ((p : ℝ) ^ a) n (π : K)) (hv : (p : 𝓞 K) ∉ v) :
    tateInvariant a π v = 0 := by
  have h : IsWeilNumber ((p ^ a : ℕ) : ℝ) n (π : K) := by exact_mod_cast hπ
  refine tateInvariant_eq_zero_of_dvd_pow (n := a * (n * Module.finrank ℚ K)) ?_ hv a
  have hmem := absNorm_mem (span {π})
  rw [mem_span_singleton] at hmem
  rw [pow_mul, ← Nat.cast_pow p, ← Nat.cast_pow, ← h.absNorm_span_singleton_sq, Nat.cast_pow]
  exact hmem.trans (dvd_pow_self _ two_ne_zero)

/-- **Sum of Tate's invariants.** Let `π` be an algebraic integer of a number field `K` that is a
Weil `p ^ a`-number of natural weight `n`, for a prime number `p`. Then Tate's invariants of `π` at
the primes of `K` over `p` add up to `n [K : ℚ] / 2`. -/
theorem IsWeilNumber.sum_tateInvariant {n : ℕ} (hp : p.Prime)
    (hπ : IsWeilNumber ((p : ℝ) ^ a) n (π : K)) :
    ∑ v ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), tateInvariant a π v =
      n * Module.finrank ℚ K / 2 := by
  have h : IsWeilNumber ((p ^ a : ℕ) : ℝ) n (π : K) := by exact_mod_cast hπ
  have hsq := h.absNorm_span_singleton_sq
  rw [← pow_mul] at hsq
  obtain ⟨c, hc⟩ :=
    Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow hp two_ne_zero hsq.symm
  rw [hc, ← pow_mul] at hsq
  have hexp : c * 2 = a * (n * Module.finrank ℚ K) := Nat.pow_right_injective hp.two_le hsq
  have ha : a ≠ 0 := by
    rintro rfl
    simpa using hπ.one_lt
  rw [sum_tateInvariant_of_absNorm_eq_pow hp hc,
    div_eq_div_iff (Nat.cast_ne_zero.2 ha) two_ne_zero]
  exact_mod_cast hexp.trans (mul_comm _ _)

/-- Tate's invariants of a Weil `p ^ a`-number `π` of weight `1` at the primes over `p`, together
with `1 / 2` at each real place, add up to the number of real places plus the number of complex
places. In particular the sum of all these local invariants is an integer. -/
theorem IsWeilNumber.sum_tateInvariant_add_nrRealPlaces_div_two (hp : p.Prime)
    (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) :
    ∑ v ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), tateInvariant a π v +
        InfinitePlace.nrRealPlaces K / 2 =
      InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K := by
  have h : IsWeilNumber ((p : ℝ) ^ a) (1 : ℕ) (π : K) := by exact_mod_cast hπ
  rw [h.sum_tateInvariant hp, Nat.cast_one, one_mul,
    ← InfinitePlace.card_add_two_mul_card_eq_rank K]
  push_cast
  ring

end NumberField

end TauCeti
