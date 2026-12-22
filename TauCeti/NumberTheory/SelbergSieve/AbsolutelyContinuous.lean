/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Cast.SetInterval
import TauCeti.Analysis.SumIntegralComparisons.AbsolutelyContinuous
import TauCeti.Data.Nat.Squarefree
import TauCeti.NumberTheory.SelbergSieve.Legendre
import TauCeti.NumberTheory.SelbergSieve.Prime.Progression
import TauCeti.NumberTheory.SelbergSieve.UnitWeight
import TauCeti.NumberTheory.SelbergSieve.WeightMass

/-!
# Büthe's weighted sieves for absolutely continuous weights

Let `f ≥ 0` be absolutely continuous on an interval `[a, b] ⊂ [0, ∞)`, with `|f| ≤ M` there, and
write `V = ∫_a^b |f'|`. Sift the natural numbers `n ∈ [a, b]` with `n ≡ ℓ (mod k)`, weighted by
`f(n)`, by the primes `p ≤ z` that do not divide `k`, whose product is
`P(z, k) = ∏_{p ≤ z, p ∤ k} p`. With total mass `k⁻¹ ∫_a^b f` and density `1 / d`, Büthe's
remainder estimate bounds every remainder of this sieve by `M + V`. This gives two upper bounds
for the weighted sum `∑ f(n)` over the members of the progression coprime to `P(z, k)`.

* The Eratosthenes form: the sum differs from `k⁻¹ (∫_a^b f) ∏_{p ≤ z, p ∤ k} (1 - 1 / p)` by
  at most `(M + V) 2^{π(z)}`, from Legendre's identity.
* The Selberg form: for `z ≥ 1`, the sum is at most
  `(∫_a^b f) / (k S_k(z)) + (M + V) H_k(z)² / S_k(z)²`, where
  `S_k(z) = ∑_{n ≤ z, (n, k) = 1} μ(n)² / φ(n)` and
  `H_k(z) = ∑_{n ≤ z, (n, k) = 1} μ(n)² σ(n) / φ(n)`,
  from Selberg's sieve with van Lint and Richert's evaluation of the absolute sum of the optimal
  weights.

These are the sieve inputs of Büthe's weighted Brun–Titchmarsh inequalities, for weights such as
the constant `1`, for which `M + V = 1`.

## Main results

* `AbsolutelyContinuousOnInterval.abs_sum_filter_coprime_sub_integral_div_mul_prod_le`: the weighted
  Eratosthenes sieve.
* `AbsolutelyContinuousOnInterval.sum_filter_coprime_le_integral_div_add`: the weighted Selberg
  sieve.

## References

* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), 289–299, arXiv:1410.7561, Propositions 3.2 and 3.3.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma Nat

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ} {a b M : ℝ}

/-- The sieve of the natural numbers `n ∈ [a, b]` with `n ≡ ℓ (mod k)`, weighted by the positive
part of `f`, sifted by the primes `p ≤ z` not dividing `k`, with mass `k⁻¹ ∫_a^b f` and density
`1 / d`. -/
private noncomputable def weightedSieve (f : ℝ → ℝ) (a b : ℝ) (k ℓ : ℕ) (z : ℝ) :
    BoundingSieve where
  support := (Icc ⌈a⌉₊ ⌊b⌋₊).filter (· ≡ ℓ [MOD k])
  prodPrimes := ∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p
  prodPrimes_squarefree :=
    Nat.squarefree_prod_of_prime fun _ hp ↦ (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  weights n := max (f n) 0
  weights_nonneg _ := le_max_right _ _
  totalMass := (∫ t in a..b, f t) / k
  nu := BoundingSieve.reciprocalNu
  nu_mult := BoundingSieve.isMultiplicative_reciprocalNu
  nu_pos_of_prime _ hp _ := BoundingSieve.reciprocalNu_pos_iff.2 hp.ne_zero
  nu_lt_one_of_prime _ hp _ := BoundingSieve.reciprocalNu_lt_one_iff.2 hp.ne_one

variable (f a b) (k ℓ : ℕ) (z : ℝ)

private theorem weightedSieve_support :
    (weightedSieve f a b k ℓ z).support = (Icc ⌈a⌉₊ ⌊b⌋₊).filter (· ≡ ℓ [MOD k]) :=
  (rfl)

private theorem weightedSieve_weights (n : ℕ) :
    (weightedSieve f a b k ℓ z).weights n = max (f n) 0 :=
  (rfl)

private theorem weightedSieve_prodPrimes :
    (weightedSieve f a b k ℓ z).prodPrimes = ∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p :=
  (rfl)

private theorem weightedSieve_totalMass :
    (weightedSieve f a b k ℓ z).totalMass = (∫ t in a..b, f t) / k :=
  (rfl)

private theorem weightedSieve_nu_apply (d : ℕ) :
    (weightedSieve f a b k ℓ z).nu d = (d : ℝ)⁻¹ :=
  BoundingSieve.reciprocalNu_apply d

private theorem prime_of_mem_filter_primesLE {p : ℕ}
    (hp : p ∈ (Nat.primesLE ⌊z⌋₊).filter (¬· ∣ k)) :
    p.Prime :=
  (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2

/-- A divisor of `P(z, k)` is coprime to `k`; `P(z, k)` is also the sieving product of the
unweighted progression sieve. -/
private theorem coprime_of_dvd_prod {d : ℕ} (hd : d ∣ ∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p) :
    k.Coprime d :=
  (BoundingSieve.coprime_of_dvd_primeProgression_prodPrimes (a := 0) (x := 0)
    (by rwa [BoundingSieve.primeProgression_prodPrimes])).symm

/-- The divisors `l` of `P(z, k)` with `l < ⌊z⌋ + 1` are the squarefree `1 ≤ l ≤ z` coprime to `k`,
so a sum over them is a sum over `1 ≤ l ≤ z` coprime to `k` weighted by `μ(l)²`. -/
private theorem sum_divisors_prod_filter_lt_eq (g : ℕ → ℝ) :
    ∑ l ∈ (∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p).divisors.filter
        (fun l : ℕ ↦ (l : ℝ) < ⌊z⌋₊ + 1), g l =
      ∑ n ∈ Icc 1 ⌊z⌋₊ with n.Coprime k, (μ n : ℝ) ^ 2 * g n := by
  have hs : ∀ p ∈ (Nat.primesLE ⌊z⌋₊).filter (¬· ∣ k), p.Prime := fun p hp ↦
    prime_of_mem_filter_primesLE k z hp
  have hsq := Nat.squarefree_prod_of_prime hs
  have hset : (∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p).divisors.filter
      (fun l : ℕ ↦ (l : ℝ) < ⌊z⌋₊ + 1) =
        (Icc 1 ⌊z⌋₊).filter (fun n ↦ n.Coprime k ∧ Squarefree n) := by
    ext l
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    rw [← Nat.cast_add_one, Nat.cast_lt, Nat.lt_add_one_iff]
    constructor
    · rintro ⟨⟨hl, hP⟩, hlz⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hl (Nat.pos_of_ne_zero hP), hlz⟩,
        (coprime_of_dvd_prod k z hl).symm, hsq.squarefree_of_dvd hl⟩
    · rintro ⟨⟨-, hlz⟩, hcop, hl⟩
      refine ⟨⟨(Nat.dvd_prod_iff_primeFactors_subset hs hl).2 fun p hp ↦ ?_,
        hsq.ne_zero⟩, hlz⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primeFactors hp).trans hlz, hpp⟩,
        hpp.coprime_iff_not_dvd.1 ?_⟩
      exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
  rw [hset, ← filter_filter, sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  split_ifs with hn
  · rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hn, Int.cast_one, one_mul]
  · rw [moebius_eq_zero_of_not_squarefree hn, Int.cast_zero, zero_pow two_ne_zero, zero_mul]

variable {f a b}

/-- A natural number in `[⌈a⌉₊, ⌊b⌋₊]` lies in `[a, b]`, for `0 ≤ b`. -/
private theorem mem_Icc_of_mem_Icc (hb : 0 ≤ b) {n : ℕ} (hn : n ∈ Icc ⌈a⌉₊ ⌊b⌋₊) :
    (n : ℝ) ∈ Set.Icc a b :=
  ⟨Nat.ceil_le.1 (mem_Icc.1 hn).1, (Nat.le_floor_iff hb).1 (mem_Icc.1 hn).2⟩

/-- The sifted sum of the weighted sieve is the sum of `f` over the members of the progression
in `[a, b]` coprime to `P(z, k)`. -/
private theorem siftedSum_weightedSieve (hb : 0 ≤ b) (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    (weightedSieve f a b k ℓ z).siftedSum =
      ∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊ with
        n ≡ ℓ [MOD k] ∧ (∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p).Coprime n, f n := by
  rw [BoundingSieve.siftedSum, ← sum_filter, weightedSieve_support, weightedSieve_prodPrimes,
    filter_filter]
  exact sum_congr rfl fun n hn ↦ by
    rw [weightedSieve_weights, max_eq_left (hf0 _ (mem_Icc_of_mem_Icc hb (mem_filter.1 hn).1))]

/-- The remainders of the weighted sieve at the divisors of `P(z, k)` are at most `M + V`, by
Büthe's remainder estimate. -/
private theorem abs_rem_weightedSieve_le (hf : AbsolutelyContinuousOnInterval f a b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) {d : ℕ}
    (hd : d ∣ ∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p) :
    |(weightedSieve f a b k ℓ z).rem d| ≤ M + ∫ t in a..b, |deriv f t| := by
  have hb := ha.trans hab
  -- The natural numbers of `[⌈a⌉₊, ⌊b⌋₊]` are the integers of `[⌈a⌉, ⌊b⌋]`.
  have hmap : (Icc ⌈a⌉₊ ⌊b⌋₊).map Nat.castEmbedding = Icc ⌈a⌉ ⌊b⌋ := by
    rw [← Int.natCast_ceil_eq_ceil ha, ← Int.natCast_floor_eq_floor hb]
    simpa [← coe_inj] using Nat.image_cast_int_Icc ⌈a⌉₊ ⌊b⌋₊
  have hsum : (weightedSieve f a b k ℓ z).multSum d =
      ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ with n ≡ ℓ [ZMOD k] ∧ (d : ℤ) ∣ n, f n := by
    rw [BoundingSieve.multSum, weightedSieve_support, ← sum_filter, filter_filter, ← hmap,
      filter_map, sum_map]
    refine sum_congr (filter_congr fun n _ ↦ ?_) fun n hn ↦ ?_
    · simp [Int.natCast_modEq_iff, Int.natCast_dvd_natCast]
    · rw [weightedSieve_weights, Nat.castEmbedding_apply, Int.cast_natCast,
        max_eq_left (hf0 _ (mem_Icc_of_mem_Icc hb (mem_filter.1 hn).1))]
  have h := hf.abs_inv_mul_integral_sub_sum_filter_modEq_dvd_le hab hM
    (coprime_of_dvd_prod k z hd) ℓ
  rw [BoundingSieve.rem, hsum, weightedSieve_nu_apply, weightedSieve_totalMass, abs_sub_comm]
  convert h using 3
  ring

/-- **Büthe's weighted Eratosthenes sieve.** Let `f ≥ 0` be absolutely continuous on
`[a, b] ⊂ [0, ∞)` with `|f| ≤ M` there. The sum of `f(n)` over the natural numbers `n ∈ [a, b]`
with `n ≡ ℓ (mod k)` and coprime to `P(z, k) = ∏_{p ≤ z, p ∤ k} p` differs from
`k⁻¹ (∫_a^b f) ∏_{p ≤ z, p ∤ k} (1 - 1 / p)` by at most `(M + ∫_a^b |f'|) 2^{π(z)}`. -/
theorem abs_sum_filter_coprime_sub_integral_div_mul_prod_le
    (hf : AbsolutelyContinuousOnInterval f a b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t) (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    |∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊ with
        n ≡ ℓ [MOD k] ∧ (∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p).Coprime n, f n -
      (∫ t in a..b, f t) / k * ∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, (1 - (p : ℝ)⁻¹)| ≤
      (M + ∫ t in a..b, |deriv f t|) * 2 ^ Nat.primeCounting ⌊z⌋₊ := by
  have hs : ∀ p ∈ (Nat.primesLE ⌊z⌋₊).filter (¬· ∣ k), p.Prime := fun p hp ↦
    prime_of_mem_filter_primesLE k z hp
  have hMV : 0 ≤ M + ∫ t in a..b, |deriv f t| :=
    add_nonneg ((abs_nonneg _).trans (hM a (Set.left_mem_Icc.2 hab)))
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _)
  -- The divisors of `P(z, k)` correspond to the subsets of its primes.
  have hcard :
      (#(weightedSieve f a b k ℓ z).prodPrimes.divisors : ℝ) ≤ 2 ^ Nat.primeCounting ⌊z⌋₊ := by
    have h := Nat.sum_divisors_prod_eq_sum_powerset hs fun _ ↦ (1 : ℕ)
    simp only [sum_const, smul_eq_mul, mul_one, card_powerset] at h
    rw [weightedSieve_prodPrimes, h, ← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Nat.pow_le_pow_right two_pos (card_filter_le _ _)
  have h := (weightedSieve f a b k ℓ z).abs_siftedSum_sub_totalMass_mul_prod_le_sum_abs_rem
  rw [siftedSum_weightedSieve k ℓ z (ha.trans hab) hf0, weightedSieve_totalMass,
    weightedSieve_prodPrimes, Nat.primeFactors_prod hs] at h
  simp only [weightedSieve_nu_apply] at h
  refine h.trans ((sum_le_sum fun d hd ↦ abs_rem_weightedSieve_le k ℓ z hf ha hab hf0 hM
    (Nat.dvd_of_mem_divisors hd)).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hcard hMV

/-- **Büthe's weighted Selberg sieve.** Let `f ≥ 0` be absolutely continuous on
`[a, b] ⊂ [0, ∞)` with `|f| ≤ M` there, and let `z ≥ 1`. The sum of `f(n)` over the natural
numbers `n ∈ [a, b]` with `n ≡ ℓ (mod k)` and coprime to `P(z, k) = ∏_{p ≤ z, p ∤ k} p` is at most
`(∫_a^b f) / (k S_k(z)) + (M + ∫_a^b |f'|) H_k(z)² / S_k(z)²`, where
`S_k(z) = ∑_{n ≤ z, (n, k) = 1} μ(n)² / φ(n)` and
`H_k(z) = ∑_{n ≤ z, (n, k) = 1} μ(n)² σ(n) / φ(n)`. -/
theorem sum_filter_coprime_le_integral_div_add
    (hf : AbsolutelyContinuousOnInterval f a b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t) (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) {z : ℝ}
    (hz : 1 ≤ z) :
    ∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊ with
        n ≡ ℓ [MOD k] ∧ (∏ p ∈ Nat.primesLE ⌊z⌋₊ with ¬p ∣ k, p).Coprime n, f n ≤
      (∫ t in a..b, f t) /
          (k * ∑ n ∈ Icc 1 ⌊z⌋₊ with n.Coprime k, (μ n : ℝ) ^ 2 / φ n) +
        (M + ∫ t in a..b, |deriv f t|) *
            (∑ n ∈ Icc 1 ⌊z⌋₊ with n.Coprime k, (μ n : ℝ) ^ 2 * σ 1 n / φ n) ^ 2 /
          (∑ n ∈ Icc 1 ⌊z⌋₊ with n.Coprime k, (μ n : ℝ) ^ 2 / φ n) ^ 2 := by
  set s := weightedSieve f a b k ℓ z
  have hnu : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹ := fun p _ _ ↦
    weightedSieve_nu_apply f a b k ℓ z p
  have hz' : 1 < (⌊z⌋₊ : ℝ) + 1 := by
    have : (1 : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff z).2 hz
    linarith
  have h := s.siftedSum_le_totalMass_div_diagonalMass_add_mul_sq hnu hz'
    fun d hd ↦ abs_rem_weightedSieve_le k ℓ z hf ha hab hf0 hM (Nat.dvd_of_mem_divisors hd)
  rw [siftedSum_weightedSieve k ℓ z (ha.trans hab) hf0, weightedSieve_totalMass,
    s.diagonalMass_eq_sum_inv_totient hnu, weightedSieve_prodPrimes,
    sum_divisors_prod_filter_lt_eq k z, sum_divisors_prod_filter_lt_eq k z] at h
  simp only [← div_eq_mul_inv, mul_div_assoc'] at h
  rw [div_div, div_pow, ← mul_div_assoc] at h
  exact h

end AbsolutelyContinuousOnInterval
