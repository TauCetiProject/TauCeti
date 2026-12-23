/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.WeilNumber.Norm
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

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

* `TauCeti.tateInvariant_mul`: the invariant is additive in `π`.
* `TauCeti.tateInvariant_eq_mul_div`: for an ideal `v` over `p`, the invariant is
  `e(v) f(v) ord_v(π) / ord_v(p ^ a)`.
* `TauCeti.tateInvariant_pow`: in the same ring `S` and at the same ideal `v`, replacing `π` and `a`
  by `π ^ n` and `a * n`, for `n ≠ 0`, does not change the number.
* `TauCeti.tateInvariant_add_tateInvariant_map`: if `π * σ π = p ^ a` for an automorphism `σ`
  of `S` and `a ≠ 0`, then for an ideal `v` over `p` the invariants at `v` and `σ v` add up to
  `e(v) f(v)`.
* `TauCeti.tateInvariant_eq_zero_of_dvd_pow`: if `π` divides a power of `p`, the invariant
  vanishes at the primes that do not contain `p`.
* `TauCeti.IsWeilNumber.sum_tateInvariant`: for a number field `K` and an algebraic integer `π`
  that is a Weil `p ^ a`-number of weight `1`, the invariants at the primes over `p` add up to
  `[K : ℚ] / 2`.
* `TauCeti.IsWeilNumber.sum_tateInvariant_add_nrRealPlaces_div_two`: adding `1 / 2` for each
  real place gives the number of infinite places of `K`.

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
multiplicity of `v` in the factorization of the ideal `(π)`. The value is `0` if `π = 0`, if
`a = 0` or if `v` is not a nonzero prime ideal. -/
noncomputable def tateInvariant (a : ℕ) (π : S) (v : Ideal S) : ℚ :=
  v.inertiaDeg ℤ * (normalizedFactors (span {π})).count v / a

open scoped Classical in
/-- The formula `f(v) ord_v(π) / a` for Tate's invariant. -/
theorem tateInvariant_def [DecidableEq (Ideal S)] (a : ℕ) (π : S) (v : Ideal S) :
    tateInvariant a π v =
      v.inertiaDeg ℤ * (normalizedFactors (span {π})).count v / a := by
  unfold tateInvariant
  congr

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

/-- In a fixed ring `S` and at a fixed ideal `v`, replacing `π` by `π ^ n` and `a` by `a * n`, for
`n ≠ 0`, does not change the number `f(v) ord_v(π) / a`. This does not compare endomorphism
algebras over the extension of degree `n` of the finite field: the center `ℚ(π ^ n)` of the new
algebra can be smaller than `ℚ(π)`, and then its places are different. -/
theorem tateInvariant_pow {n : ℕ} (hn : n ≠ 0) (a : ℕ) (π : S) (v : Ideal S) :
    tateInvariant (a * n) (π ^ n) v = tateInvariant a π v := by
  classical
  rw [tateInvariant_def, tateInvariant_def, ← span_singleton_pow, normalizedFactors_pow,
    Multiset.count_nsmul]
  push_cast
  field_simp

/-- If `π` divides a power of `p`, then Tate's invariant of `π` vanishes at every ideal that
does not contain `p`. -/
theorem tateInvariant_eq_zero_of_dvd_pow {n : ℕ} (hπ : π ∣ (p : S) ^ n) (hv : (p : S) ∉ v)
    (a : ℕ) : tateInvariant a π v = 0 := by
  classical
  have hcount : (normalizedFactors (span {π})).count v = 0 := by
    refine Multiset.count_eq_zero.2 fun h ↦ hv ?_
    have hπv : π ∈ v := le_of_dvd (dvd_of_mem_normalizedFactors h) (mem_span_singleton_self π)
    exact (isPrime_of_prime (prime_of_normalized_factor v h)).mem_of_pow_mem n
      (v.mem_of_dvd hπ hπv)
  simp [tateInvariant_def, hcount]

section LiesOver

variable [v.LiesOver (span {(p : ℤ)})]

/-- The ramification index over `ℤ` of an ideal `v` over `(p)` is its multiplicity in `(p)`. -/
private theorem ramificationIdx_int_eq_count [DecidableEq (Ideal S)] (hp : (p : S) ≠ 0) :
    v.ramificationIdx ℤ = (normalizedFactors (span {(p : S)})).count v := by
  have := IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(p : ℤ)}) v
    (by simpa [map_span] using hp)
  rw [map_span, Set.image_singleton, map_natCast] at this
  convert this

/-- For an ideal `v` over a natural number `p` that is not zero in `S`, Tate's invariant is
`e(v) f(v) ord_v(π) / ord_v(p ^ a)`, with the ramification index `e(v)` and the residue degree
`f(v)` over `ℤ`. -/
theorem tateInvariant_eq_mul_div [DecidableEq (Ideal S)] (hp : (p : S) ≠ 0) (a : ℕ) (π : S) :
    tateInvariant a π v =
      (v.ramificationIdx ℤ * v.inertiaDeg ℤ : ℕ) * (normalizedFactors (span {π})).count v /
        (normalizedFactors (span {(p : S) ^ a})).count v := by
  -- If `v` does not divide `(π)`, for example if `v` is not prime, both sides are `0`.
  by_cases hv : (normalizedFactors (span {π})).count v = 0
  · simp [tateInvariant_def, hv]
  have hprime : v.IsPrime :=
    isPrime_of_prime (prime_of_normalized_factor v (Multiset.count_ne_zero.1 hv))
  have hpv : (p : S) ∈ v := by
    simpa using (mem_of_liesOver v (span {(p : ℤ)}) p).1 (mem_span_singleton_self _)
  have he : v.ramificationIdx ℤ ≠ 0 := by
    rw [ramificationIdx_int_eq_count hp, Multiset.count_ne_zero,
      Ideal.mem_normalizedFactors_iff (by simpa using hp), span_singleton_le_iff_mem]
    exact ⟨hprime, hpv⟩
  rw [tateInvariant_def, ← span_singleton_pow, normalizedFactors_pow, Multiset.count_nsmul,
    ← ramificationIdx_int_eq_count hp]
  push_cast
  field_simp

open scoped Pointwise in
/-- If `π * σ π = p ^ a` for an automorphism `σ` of `S`, then Tate's invariants of `π` at an ideal
`v` over `p` and at `σ v` add up to the product `e(v) f(v)` of the ramification index and the
residue degree over `ℤ`. -/
theorem tateInvariant_add_tateInvariant_map (hp : (p : S) ≠ 0) (ha : a ≠ 0) (σ : S ≃+* S)
    (h : π * σ π = (p : S) ^ a) :
    tateInvariant a π v + tateInvariant a π (v.map σ) =
      (v.ramificationIdx ℤ * v.inertiaDeg ℤ : ℕ) := by
  classical
  obtain ⟨hπ, hσπ⟩ := mul_ne_zero_iff.1 (h ▸ pow_ne_zero a hp)
  have hmap : (span {σ π}).map (σ : S →+* S) = span {π} := by
    have hσσ : σ (σ π) = π := by
      apply mul_left_cancel₀ hσπ
      rw [← map_mul, h, map_pow, map_natCast, ← h, mul_comm]
    rw [map_span, Set.image_singleton]
    exact congrArg (fun x ↦ span {x}) hσσ
  have hcount : (normalizedFactors (span {π})).count (v.map (σ : S →+* S)) =
      (normalizedFactors (span {σ π})).count v := by
    rw [← hmap, count_normalizedFactors_map_of_ringEquiv]
  have hdeg : (v.map (σ : S →+* S)).inertiaDeg ℤ = v.inertiaDeg ℤ := by
    have := inertiaDeg_smul ℤ v (σ : RingAut S)
    rwa [Ideal.pointwise_smul_def] at this
  have hsum : (normalizedFactors (span {π})).count v +
      (normalizedFactors (span {σ π})).count v = a * v.ramificationIdx ℤ := by
    rw [← Multiset.count_add, ← normalizedFactors_mul (by simpa using hπ) (by simpa using hσπ),
      span_singleton_mul_span_singleton, h, ← span_singleton_pow, normalizedFactors_pow,
      Multiset.count_nsmul, ← ramificationIdx_int_eq_count hp]
  rw [tateInvariant_def, tateInvariant_def, hcount, hdeg, ← add_div, ← mul_add,
    div_eq_iff (Nat.cast_ne_zero.2 ha), mul_comm (v.ramificationIdx ℤ)]
  exact_mod_cast (congrArg (v.inertiaDeg ℤ * ·) hsum).trans (by ring)

/-- If `π * σ π = p ^ a` and the automorphism `σ` fixes an ideal `v` over `p`, then Tate's
invariant at `v` is half the product `e(v) f(v)` of the ramification index and the residue degree
over `ℤ`. -/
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

/-- Let `π` be an algebraic integer of a number field `K` that is a Weil `p ^ a`-number of weight
`1`, for a prime number `p`. Then Tate's invariants of `π` vanish at every ideal that does not
contain `p`. -/
theorem IsWeilNumber.tateInvariant_eq_zero {v : Ideal (𝓞 K)}
    (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) (hv : (p : 𝓞 K) ∉ v) :
    tateInvariant a π v = 0 := by
  have h : IsWeilNumber ((p ^ a : ℕ) : ℝ) (1 : ℕ) (π : K) := by exact_mod_cast hπ
  refine tateInvariant_eq_zero_of_dvd_pow (n := a * (1 * Module.finrank ℚ K)) ?_ hv a
  have hmem := absNorm_mem (span {π})
  rw [mem_span_singleton] at hmem
  rw [pow_mul, ← Nat.cast_pow p, ← Nat.cast_pow, ← h.absNorm_span_singleton_sq, Nat.cast_pow]
  exact hmem.trans (dvd_pow_self _ two_ne_zero)

/-- **Sum of Tate's invariants.** Let `π` be an algebraic integer of a number field `K` that is a
Weil `p ^ a`-number of weight `1`, for a prime number `p`. Then Tate's invariants of `π` at the
primes of `K` over `p` add up to `[K : ℚ] / 2`. -/
theorem IsWeilNumber.sum_tateInvariant (hp : p.Prime)
    (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) :
    ∑ v ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), tateInvariant a π v =
      Module.finrank ℚ K / 2 := by
  have h : IsWeilNumber ((p ^ a : ℕ) : ℝ) (1 : ℕ) (π : K) := by exact_mod_cast hπ
  have hsq := h.absNorm_span_singleton_sq
  rw [one_mul, ← pow_mul] at hsq
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).1
    ((dvd_pow_self _ two_ne_zero).trans hsq.dvd)
  rw [hc, ← pow_mul] at hsq
  have hexp : c * 2 = a * Module.finrank ℚ K := Nat.pow_right_injective hp.two_le hsq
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
  rw [hπ.sum_tateInvariant hp, ← InfinitePlace.card_add_two_mul_card_eq_rank K]
  push_cast
  ring

end NumberField

end TauCeti
