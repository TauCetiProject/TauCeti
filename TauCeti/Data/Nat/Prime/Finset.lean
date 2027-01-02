/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Order.SuccPred.Nat

/-!
# Finite sets of primes: ordered prime factorizations and smallest prime factors

By unique factorization, a natural number `s` has at most two ordered factorizations `s = p * q`
into two primes, namely `(p, q)` and `(q, p)`, and at most one with a prime `p` and `0 < q ≤ p`.
Also, the smallest prime factor of any `1 < n ≤ N`
is a prime in `[1, N]`. The prime factors of the least common multiple of two nonzero natural
numbers are exactly those of its two inputs, so for any predicate at most the two filtered counts
add up. If `p ^ 2 ∣ N`, then `N / p` has the same prime factors as `N`. The elements of a
divisibility chain of proper divisors of `m > 1` all divide `m / l` for one prime factor `l` of `m`.

## Main results

* `Nat.card_le_two_of_forall_prime_mul_eq`: a finite set of ordered pairs of primes with a fixed
  product `s` has at most two elements.
* `Nat.injOn_mul_of_prime_of_le`: the map `(p, q) ↦ p * q` is injective on pairs with `p` prime
  and `0 < q ≤ p`.
* `Nat.minFac_mem_filter_prime_Icc`: for `1 < n ≤ N`, `n.minFac` is a prime in `Finset.Icc 1 N`.
* `Nat.primeFactors_lcm`: the prime factors of `m.lcm n` are those of `m` or `n`.
* `Nat.primeFactors_div_of_sq_dvd`: if `p ^ 2 ∣ N`, then `N / p` and `N` have the same prime
  factors.
* `Nat.exists_mem_primeFactors_forall_dvd_div`: a divisibility chain of proper divisors of `m > 1`
  lies in the divisors of `m / l` for some prime factor `l` of `m`.
-/

public section

namespace Nat

/-- A finite set of ordered pairs `(p, q)` of primes with `p * q = s` has at most two elements: by
unique factorization it is contained in `{(p₁, p₂), (p₂, p₁)}` for any one of its elements. -/
theorem card_le_two_of_forall_prime_mul_eq {T : Finset (ℕ × ℕ)} {s : ℕ}
    (hT : ∀ x ∈ T, x.1.Prime ∧ x.2.Prime ∧ x.1 * x.2 = s) : T.card ≤ 2 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨⟨p₁, p₂⟩, h12⟩
  · simp
  obtain ⟨hp₁, hp₂, hmul⟩ := hT _ h12
  refine (Finset.card_le_card fun ⟨p, q⟩ hpq => ?_).trans
    (Finset.card_le_two (a := (p₁, p₂)) (b := (p₂, p₁)))
  obtain ⟨hp, -, hmul'⟩ := hT _ hpq
  dsimp only at hp₁ hp₂ hmul hp hmul'
  rcases hp.dvd_mul.mp (⟨q, hmul.trans hmul'.symm⟩ : p ∣ p₁ * p₂) with h | h
  · obtain rfl := (prime_dvd_prime_iff_eq hp hp₁).mp h
    obtain rfl : q = p₂ := mul_left_cancel₀ hp.ne_zero (hmul'.trans hmul.symm)
    simp
  · obtain rfl := (prime_dvd_prime_iff_eq hp hp₂).mp h
    obtain rfl : q = p₁ :=
      mul_left_cancel₀ hp.ne_zero (hmul'.trans (hmul.symm.trans (mul_comm _ _)))
    simp

/-- The product map `(p, q) ↦ p * q` is injective on the pairs of natural numbers with `p` prime
and `0 < q ≤ p`. In particular it is injective on pairs of primes `q < p`. -/
theorem injOn_mul_of_prime_of_le :
    Set.InjOn (fun pq : ℕ × ℕ ↦ pq.1 * pq.2) {pq | pq.1.Prime ∧ 0 < pq.2 ∧ pq.2 ≤ pq.1} := by
  -- the prime `p` divides `p' * q'`, so it divides `p'` or `q'`, and both are at most `p'`
  have key {p q p' q' : ℕ} (hp : p.Prime) (hq' : 0 < q') (hqp' : q' ≤ p')
      (h : p * q = p' * q') : p ≤ p' := by
    rcases hp.dvd_mul.mp (⟨q, h.symm⟩ : p ∣ p' * q') with hd | hd
    · exact Nat.le_of_dvd (hq'.trans_le hqp') hd
    · exact (Nat.le_of_dvd hq' hd).trans hqp'
  rintro ⟨p, q⟩ ⟨hp, hq, hqp⟩ ⟨p', q'⟩ ⟨hp', hq', hqp'⟩ h
  dsimp only at h hp hq hqp hp' hq' hqp'
  obtain rfl := (key hp hq' hqp' h).antisymm (key hp' hq hqp h.symm)
  rw [Nat.eq_of_mul_eq_mul_left hp.pos h]

/-- For `1 < n ≤ N`, the smallest prime factor `n.minFac` is a prime in `Finset.Icc 1 N`. -/
theorem minFac_mem_filter_prime_Icc {n N : ℕ} (hn : 1 < n) (hnN : n ≤ N) :
    n.minFac ∈ (Finset.Icc 1 N).filter Nat.Prime := by
  have hp := minFac_prime hn.ne'
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (minFac_le (zero_lt_one.trans hn)).trans hnN⟩, hp⟩

/-- The prime factors of the least common multiple of two nonzero naturals form the union
of their sets of prime factors. -/
theorem primeFactors_lcm {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m.lcm n).primeFactors = m.primeFactors ∪ n.primeFactors := by
  ext p
  by_cases hp : p.Prime
  · simp [mem_primeFactors, hp, hm, hn, lcm_ne_zero hm hn, hp.dvd_lcm]
  · simp [mem_primeFactors, hp]

/-- For any predicate `P`, the prime factors of `m.lcm n` satisfying `P` number at most those of
`m` plus those of `n`. -/
theorem card_filter_primeFactors_lcm_le (m n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((m.lcm n).primeFactors.filter P).card ≤
      (m.primeFactors.filter P).card + (n.primeFactors.filter P).card := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [primeFactors_lcm hm hn, Finset.filter_union]
  exact Finset.card_union_le _ _

/-- If `p ^ 2 ∣ N`, then `N / p` has the same prime factors as `N`: `p` divides `N / p`, so `N`
divides `(N / p) ^ 2`. For `N = 0` both sets are empty. -/
theorem primeFactors_div_of_sq_dvd {N p : ℕ} (hN : p ^ 2 ∣ N) :
    (N / p).primeFactors = N.primeFactors := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Nat.zero_div]
  have hpN : p ∣ N := (dvd_pow_self p two_ne_zero).trans hN
  have hpNp : p ∣ N / p := (Nat.dvd_div_iff_mul_dvd hpN).mpr (by rwa [← sq])
  have hdvd : N ∣ (N / p) ^ 2 := by
    rw [sq]
    nth_rw 1 [← Nat.mul_div_cancel' hpN]
    exact mul_dvd_mul_right hpNp _
  have hNp : N / p ≠ 0 := fun h0 ↦ hN0 (Nat.eq_zero_of_zero_dvd (h0 ▸ Nat.div_dvd_of_dvd hpN))
  exact (primeFactors_mono (Nat.div_dvd_of_dvd hpN) hN0).antisymm <|
    (primeFactors_mono hdvd (pow_ne_zero 2 hNp)).trans (primeFactors_pow _ two_ne_zero).subset

/-- If a set `S` of proper divisors of `m > 1` is a chain for divisibility, its elements all divide
`m / l` for some prime divisor `l` of `m`. -/
theorem exists_mem_primeFactors_forall_dvd_div {m : ℕ} (hm : 1 < m) {S : Set ℕ}
    (hS : ∀ k ∈ S, k ∣ m ∧ k ≠ m) (hSc : IsChain (· ∣ ·) S) :
    ∃ l ∈ m.primeFactors, ∀ k ∈ S, k ∣ m / l := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  obtain rfl | hne := S.eq_empty_or_nonempty
  · obtain ⟨l, hl⟩ := nonempty_primeFactors.2 hm
    exact ⟨l, hl, by simp⟩
  -- All elements of `S` divide the largest one, `k`. Take a prime `l` with `k ∣ m / l`.
  have hbdd : BddAbove S := ⟨m, fun k hk ↦ le_of_dvd hm0 (hS k hk).1⟩
  obtain ⟨k, hkS, hk⟩ := hbdd.exists_isGreatest_of_nonempty hne
  obtain ⟨l, hl, hlm, hkl⟩ := exists_prime_and_dvd_and_dvd_div (hS k hkS).1 (hS k hkS).2
  refine ⟨l, mem_primeFactors.2 ⟨hl, hlm, hm0.ne'⟩, fun k' hk' ↦ dvd_trans ?_ hkl⟩
  refine (hSc.total hk' hkS).elim id fun h ↦ ?_
  exact ((hk hk').antisymm (le_of_dvd (pos_of_dvd_of_pos (hS k' hk').1 hm0) h)).dvd

end Nat
