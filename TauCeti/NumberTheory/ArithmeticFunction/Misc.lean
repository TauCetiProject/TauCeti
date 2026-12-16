/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.NatDivisors
import TauCeti.NumberTheory.Divisors

/-!
# Dirichlet convolutions: weighted hyperbola sums, prime powers and restricted divisor sums

Mathlib's `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum` rewrites `∑_{0<n≤N} (f * g)(n)` as a sum
over the hyperbola `mℓ ≤ N`. This file adds the weighted form, where each term carries a weight
`w(n)` with values in a module; the weight stays attached to the product `mℓ`, so it need not be
multiplicative (for instance `w(n) = e(nα)`). The proof follows the plan of Mathlib's
`ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`, through
`Nat.divisorsAntidiagonal_eq_prod_filter_of_le`. It also proves Dirichlet's hyperbola method,
which splits the hyperbola `ab ≤ N` at `a = u` and `b = v` and counts the corner `a ≤ u`, `b ≤ v`
twice; with `u = v = ⌊√N⌋` both pieces are sums of length `√N`.

The file also evaluates a Dirichlet convolution at a prime power `p ^ k` as a sum over the pairs
of exponents with sum `k`, so at a prime `p` as `f(1) g(p) + f(p) g(1)`, and records the
elementary bound `z ^ Ω n ≤ n`, for `n ≠ 0` all of whose prime factors are at least `z`, on the
number `Ω n` of prime factors of `n` counted with multiplicity; in particular `2 ^ Ω n ≤ n`.

For multiplicative `f` and fixed `k`, the sum `∑ f(d)` over the divisors `d` of `n` with
`dᵏ ∣ n` is again multiplicative in `n`, because for coprime `m` and `n` these divisors of `m * n`
split uniquely as products of the corresponding divisors of `m` and of `n`
(`Nat.Coprime.divisors_filter_pow_dvd_mul`).

At a prime `p`, the product `∏ᵖ q ∣ p, f q` over the prime factors of `p` is just `f p`
(`ArithmeticFunction.prodPrimeFactors_apply_prime`).

Splitting the hyperbola `kℓ ≤ N` at `ℓ = N / (K + 1)` leaves a tail in which only `k ≤ K`
occurs; exchanging its two sums (`TauCeti.sum_Ioc_mul_sum_Icc_div_comm`) is the step behind the
hyperbola decompositions of summatory functions of Dirichlet convolutions.

Finally, for `n ≠ 0` the divisor count is `d(n) = ∏_{p ∈ n.primeFactors} (v_p(n) + 1)`, so
`log d(n) = ∑_{p ∈ n.primeFactors} log (v_p(n) + 1)`. This logarithmic identity also holds at
`n = 0`, where `d(0) = 0`, the set `Nat.primeFactors 0` is empty, and both sides are zero
(`Nat.log_card_divisors`). It is the form used to bound the maximal order of `d(n)`.

## Main results

* `ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum`:
  `∑_{0<n≤N} (f * g)(n) • w(n) = ∑_{0<m≤N} f(m) • ∑_{0<ℓ≤N/m} g(ℓ) • w(mℓ)`.
* `ArithmeticFunction.sum_Ioc_mul_add_mul_eq_sum_sum_add_sum_sum`: Dirichlet's hyperbola method,
  `∑_{n ≤ N} (f * g)(n) + F(u) G(v) = ∑_{a ≤ u} f(a) G(N / a) + ∑_{b ≤ v} F(N / b) g(b)` for
  `u v ≤ N < (u + 1) (v + 1)`, with `F`, `G` the summatory functions of `f`, `g`.
* `ArithmeticFunction.mul_apply_prime_pow`:
  `(f * g)(p ^ k) = ∑_{i + j = k} f(p ^ i) g(p ^ j)` for a prime `p`.
* `ArithmeticFunction.mul_apply_prime`: `(f * g)(p) = f(1) g(p) + f(p) g(1)` for a prime `p`.
* `ArithmeticFunction.pow_cardFactors_le`: `z ^ Ω n ≤ n` for `n ≠ 0` all of whose prime factors
  are at least `z`, since `n` is the product of its `Ω n` prime factors, counted with multiplicity.
* `ArithmeticFunction.two_pow_cardFactors_le`: `2 ^ Ω n ≤ n` for `n ≠ 0`, the case `z = 2`.
* `ArithmeticFunction.IsMultiplicative.sum_divisors_filter_pow_dvd_mul`: for multiplicative `f`,
  `n ↦ ∑_{dᵏ ∣ n} f(d)` is multiplicative.
* `TauCeti.sum_Ioc_mul_sum_Icc_div_comm`: the part `N / (K + 1) < ℓ ≤ N` of the hyperbola sum
  `∑_{ℓ ≤ N} a(ℓ) ∑_{k ≤ N / ℓ} b(k)` is `∑_{k ≤ K} (∑_{N / (K + 1) < ℓ ≤ N / k} a(ℓ)) b(k)`.
* `Nat.log_card_divisors`: the logarithm of the number of divisors of `n` is
  `∑_{p ∈ n.primeFactors} log (v_p(n) + 1)`, for every `n`.
-/

public section

open Finset

namespace ArithmeticFunction

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- Summing a Dirichlet convolution `f * g` against an arbitrary weight `w` over `0 < n ≤ N` is
the sum of `f(m) g(ℓ) w(mℓ)` over the hyperbola `mℓ ≤ N`. The weight stays attached to the
product `mℓ`; it need not be multiplicative. -/
theorem sum_Ioc_mul_smul_eq_sum_sum (f g : ArithmeticFunction R) (w : ℕ → A) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (f * g) n • w n =
      ∑ m ∈ Ioc 0 N, f m • ∑ ℓ ∈ Ioc 0 (N / m), g ℓ • w (m * ℓ) := by
  calc ∑ n ∈ Ioc 0 N, (f * g) n • w n
      = ∑ n ∈ Ioc 0 N, ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 = n,
          (f x.1 * g x.2) • w (x.1 * x.2) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [mem_Ioc] at hn
        rw [ArithmeticFunction.mul_apply, sum_smul,
          Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
        exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
    _ = ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ∈ Ioc 0 N, (f x.1 * g x.2) • w (x.1 * x.2) :=
        sum_fiberwise_eq_sum_filter _ _ _ _
    _ = ∑ m ∈ Ioc 0 N, ∑ ℓ ∈ Ioc 0 N with m * ℓ ≤ N, (f m * g ℓ) • w (m * ℓ) := by
        rw [sum_filter, sum_product]
        refine sum_congr rfl fun m hm ↦ ?_
        rw [sum_filter]
        refine sum_congr rfl fun ℓ hℓ ↦ ?_
        simp only [mem_Ioc] at hm hℓ
        have : 0 < m * ℓ := Nat.mul_pos hm.1 hℓ.1
        simp [this]
    _ = ∑ m ∈ Ioc 0 N, f m • ∑ ℓ ∈ Ioc 0 (N / m), g ℓ • w (m * ℓ) := by
        refine sum_congr rfl fun m hm ↦ ?_
        rw [smul_sum]
        have hm : 0 < m := (mem_Ioc.1 hm).1
        have : {ℓ ∈ Ioc 0 N | m * ℓ ≤ N} = Ioc 0 (N / m) := by
          ext ℓ
          simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hm, mul_comm ℓ m]
          constructor
          · exact fun h ↦ ⟨h.1.1, h.2⟩
          · exact fun h ↦ ⟨⟨h.1, h.2.trans' (Nat.le_mul_of_pos_left ℓ hm)⟩, h.2⟩
        rw [this]
        exact sum_congr rfl fun ℓ _ ↦ (smul_smul _ _ _).symm

/-- **Dirichlet's hyperbola method**: if `u v ≤ N < (u + 1) (v + 1)`, then every pair `(a, b)`
with `a b ≤ N` has `a ≤ u` or `b ≤ v`, and every pair with `a ≤ u` and `b ≤ v` has `a b ≤ N`, so
`∑_{n ≤ N} (f * g)(n) + F(u) G(v) = ∑_{a ≤ u} f(a) G(N / a) + ∑_{b ≤ v} F(N / b) g(b)`, where
`F` and `G` are the summatory functions of `f` and `g`. The usual choice is `u = v = ⌊√N⌋`. -/
theorem sum_Ioc_mul_add_mul_eq_sum_sum_add_sum_sum (f g : ArithmeticFunction R) {N u v : ℕ}
    (huv : u * v ≤ N) (hN : N < (u + 1) * (v + 1)) :
    ∑ n ∈ Ioc 0 N, (f * g) n + (∑ a ∈ Ioc 0 u, f a) * ∑ b ∈ Ioc 0 v, g b =
      ∑ a ∈ Ioc 0 u, f a * ∑ b ∈ Ioc 0 (N / a), g b +
        ∑ b ∈ Ioc 0 v, (∑ a ∈ Ioc 0 (N / b), f a) * g b := by
  set M := max u N
  -- Extend the outer sum to `a ≤ max u N`: the added terms have `N / a = 0`.
  have hext : ∑ a ∈ Ioc 0 N, f a * ∑ b ∈ Ioc 0 (N / a), g b =
      ∑ a ∈ Ioc 0 M, f a * ∑ b ∈ Ioc 0 (N / a), g b := by
    refine sum_subset (Ioc_subset_Ioc_right (le_max_right u N)) fun a ha haN ↦ ?_
    have : N < a := by simp only [mem_Ioc, not_and, not_le] at ha haN; exact haN ha.1
    simp [Nat.div_eq_of_lt this]
  -- For `u < a`, every `b ≤ N / a` is at most `v`; exchange the two sums of the tail.
  have htail : ∑ a ∈ Ioc u M, f a * ∑ b ∈ Ioc 0 (N / a), g b =
      ∑ b ∈ Ioc 0 v, (∑ a ∈ Ioc u (N / b), f a) * g b := by
    have hmem (a b : ℕ) :
        (a ∈ Ioc u M ∧ b ∈ Ioc 0 (N / a)) ↔ (a ∈ Ioc u (N / b) ∧ b ∈ Ioc 0 v) := by
      simp only [mem_Ioc]
      constructor
      · rintro ⟨⟨hua, -⟩, hb, hbN⟩
        have ha : 0 < a := by omega
        rw [Nat.le_div_iff_mul_le ha] at hbN
        refine ⟨⟨hua, (Nat.le_div_iff_mul_le hb).2 (by rwa [mul_comm])⟩, hb, ?_⟩
        by_contra! hv
        have : (u + 1) * (v + 1) ≤ b * a :=
          (Nat.mul_le_mul (by omega) hv).trans_eq (mul_comm _ _)
        omega
      · rintro ⟨⟨hua, haN⟩, hb, -⟩
        have ha : 0 < a := by omega
        refine ⟨⟨hua, (haN.trans (Nat.div_le_self _ _)).trans (le_max_right _ _)⟩, hb, ?_⟩
        rw [Nat.le_div_iff_mul_le hb] at haN
        exact (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm])
    simp_rw [mul_sum, sum_mul]
    exact sum_comm' hmem
  rw [sum_Ioc_mul_eq_sum_sum, hext, ← sum_Ioc_consecutive _ (Nat.zero_le u) (le_max_left u N),
    htail, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun b hb ↦ ?_
  have hb : 0 < b ∧ b ≤ v := mem_Ioc.1 hb
  have hu : u ≤ N / b :=
    (Nat.le_div_iff_mul_le hb.1).2 ((Nat.mul_le_mul_left u hb.2).trans huv)
  rw [← add_mul, add_comm, sum_Ioc_consecutive _ (Nat.zero_le u) hu]

/-- At a prime power, a Dirichlet convolution is the sum over the pairs of exponents with sum `k`:
`(f * g)(p ^ k) = ∑_{i + j = k} f(p ^ i) g(p ^ j)`. -/
theorem mul_apply_prime_pow (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ ij ∈ antidiagonal k, f (p ^ ij.1) * g (p ^ ij.2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f (p ^ i) * g (p ^ j))]
  exact sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Nat.lt_succ_iff.1 (mem_range.1 hi)) hp.pos]

/-- At a prime `p`, a Dirichlet convolution has the two terms at `(1, p)` and `(p, 1)`:
`(f * g)(p) = f(1) g(p) + f(p) g(1)`. -/
theorem mul_apply_prime (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f 1 * g p + f p * g 1 := by
  simpa [Finset.Nat.antidiagonal_succ, add_comm] using mul_apply_prime_pow f g hp 1

open scoped ArithmeticFunction.Omega in
/-- If every prime factor of `n ≠ 0` is at least `z`, then `z ^ Ω n ≤ n`: the number `n` is the
product of its `Ω n` prime factors, counted with multiplicity. -/
theorem pow_cardFactors_le {z n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, z ≤ p) :
    z ^ Ω n ≤ n := by
  conv_rhs => rw [← Nat.prod_primeFactorsList hn]
  rw [cardFactors_apply]
  exact List.pow_length_le_prod _ _ fun p hp ↦ h p (by simpa using hp)

open scoped ArithmeticFunction.Omega in
/-- A nonzero natural number `n` is at least `2 ^ Ω n`, since each of its `Ω n` prime factors
(counted with multiplicity) is at least `2`. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ Ω n ≤ n :=
  pow_cardFactors_le hn fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le

/-- For multiplicative `f`, the sum of `f` over the divisors `d` of `n` with `d ^ k ∣ n` is
multiplicative in `n`. -/
theorem IsMultiplicative.sum_divisors_filter_pow_dvd_mul {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (k : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    ∑ d ∈ (m * n).divisors with d ^ k ∣ m * n, f d =
      (∑ d ∈ m.divisors with d ^ k ∣ m, f d) * ∑ d ∈ n.divisors with d ^ k ∣ n, f d := by
  rw [hmn.divisors_filter_pow_dvd_mul, sum_image, sum_mul_sum, sum_product]
  · refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hf.map_mul_of_coprime ?_
    exact (hmn.coprime_dvd_left (Nat.dvd_of_mem_divisors (mem_filter.1 ha).1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors (mem_filter.1 hb).1)
  · exact hmn.mul_injOn_divisors.mono <| coe_subset.2 <|
      product_subset_product (filter_subset _ _) (filter_subset _ _)

/-- At a prime `p`, the product of `f` over the prime factors of `p` is `f p`. -/
theorem prodPrimeFactors_apply_prime {M : Type*} [CommMonoidWithZero M] (f : ℕ → M) {p : ℕ}
    (hp : p.Prime) : prodPrimeFactors f p = f p := by
  rw [prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]

end ArithmeticFunction

namespace TauCeti

/-- **The tail of a Dirichlet hyperbola**: in `∑_{ℓ ≤ N} a(ℓ) ∑_{k ≤ N / ℓ} b(k)`, the terms with
`N / (K + 1) < ℓ` only involve `k ≤ K`, and exchanging the two sums writes them as a sum over
`k ≤ K` of `b(k)` against the sum of `a` over `N / (K + 1) < ℓ ≤ N / k`. -/
theorem sum_Ioc_mul_sum_Icc_div_comm {R : Type*} [NonUnitalNonAssocSemiring R] (a b : ℕ → R)
    (N K : ℕ) :
    ∑ ℓ ∈ Ioc (N / (K + 1)) N, a ℓ * ∑ k ∈ Icc 1 (N / ℓ), b k =
      ∑ k ∈ Icc 1 K, (∑ ℓ ∈ Ioc (N / (K + 1)) (N / k), a ℓ) * b k := by
  simp_rw [mul_sum, sum_mul]
  refine sum_comm' fun ℓ k ↦ ?_
  simp only [mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hℓ, -⟩, hk1, hk⟩
    have hℓ0 : 0 < ℓ := (Nat.zero_le _).trans_lt hℓ
    have hNℓ := (Nat.div_lt_iff_lt_mul K.succ_pos).1 hℓ
    rw [Nat.le_div_iff_mul_le hℓ0] at hk
    refine ⟨⟨hℓ, (Nat.le_div_iff_mul_le hk1).2 (by linarith)⟩, hk1, ?_⟩
    by_contra! h
    nlinarith
  · rintro ⟨⟨hℓ, hℓk⟩, hk1, hkK⟩
    have hℓ0 : 0 < ℓ := (Nat.zero_le _).trans_lt hℓ
    rw [Nat.le_div_iff_mul_le hk1] at hℓk
    exact ⟨⟨hℓ, by nlinarith⟩, hk1, (Nat.le_div_iff_mul_le hℓ0).2 (by linarith)⟩

end TauCeti

namespace Nat

/-- The logarithm of the number of divisors of `n` is the sum of `log (v_p(n) + 1)` over
`p ∈ n.primeFactors`. For `n ≠ 0` this is the logarithm of `d(n) = ∏ (v_p(n) + 1)`; at `n = 0`
the set `Nat.primeFactors 0` is empty and both sides are zero. -/
theorem log_card_divisors (n : ℕ) :
    Real.log (#n.divisors) = ∑ p ∈ n.primeFactors, Real.log (n.factorization p + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.card_divisors hn, Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_add, Nat.cast_one]
    · intro p _
      positivity

end Nat
