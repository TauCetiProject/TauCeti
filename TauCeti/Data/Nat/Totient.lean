/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases

/-!
# Euler products and small values of the totient

Mathlib's `Nat.totient_eq_one_iff` says that `φ(n) = 1` exactly for `n = 1` and `n = 2`. This file
specialises it to prime powers: `φ(p ^ k) = 1` exactly when `k = 0`, or `p = 2` and `k = 1`. It
also lists the `n` with `φ(n) ≤ 2`; the positive ones are the orders of the roots of unity of
degree at most two over `ℚ`. Mathlib's product formula `Nat.totient_eq_mul_prod_factors`,
`φ(n) = n ∏_{p ∣ n} (1 - p⁻¹)`, is stated in `ℚ`; this file extends its reciprocal form
`∏_{p ∣ n} (1 - p⁻¹)⁻¹ = n / φ(n)`, used for Euler products, to any field in which `n` does not
vanish. It also shows `φ(ℓ ^ (m + 1)) = ℓ ^ m φ(ℓ)` for every `ℓ`, so that the totients of the
positive powers of any `n > 1` are strictly increasing.

## Main results

* `TauCeti.Nat.totient_prime_pow_eq_one_iff`: for a prime `p`, `φ(p ^ k) = 1` iff `k = 0`, or
  `p = 2` and `k = 1`.
* `TauCeti.Nat.totient_le_two_iff`: `φ(n) ≤ 2` iff `n ∈ {0, 1, 2, 3, 4, 6}`.
* `TauCeti.Nat.one_lt_totient_iff`: `1 < φ(n)` iff `n > 2`.
* `TauCeti.Nat.mod_eq_one_or_eq_sub_one_of_totient_le_two`: when `φ(m) ≤ 2`, the only residues
  modulo `m` prime to `m` are `1` and `m - 1`.
* `Nat.cast_totient_mul_prod_primeFactors`: Mathlib's `Nat.totient_mul_prod_primeFactors`,
  `φ(n) ∏_{p ∣ n} p = n ∏_{p ∣ n} (p - 1)`, cast into a commutative ring.
* `TauCeti.Nat.prod_inv_one_sub_inv_eq_div_totient`: if `n` is nonzero in the field `K`, then
  `∏_{p ∣ n} (1 - p⁻¹)⁻¹ = n / φ(n)` in `K`.
* `Nat.totient_mul_of_primeFactors_subset`: if `k` introduces no new prime factors into `n`,
  then `φ(nk) = k φ(n)`.
* `Nat.totient_eq_prod_primeFactors_sub_one`: `φ(n) = ∏_{p ∣ n} (p - 1)` for squarefree `n`.
* `Nat.cast_totient_eq_prod_primeFactors_sub_one`: the squarefree formula in any commutative ring.
* `Nat.totient_pow_succ`: `φ(ℓ ^ (m + 1)) = ℓ ^ m φ(ℓ)` for every `ℓ`.
* `Nat.sum_map_totient_sort_divisors`: the totients of the elements of `n.divisors`, in increasing
  order, sum to `n`.
* `Nat.sum_range_totient_prime_pow`: `∑_{i ≤ k} φ(p ^ i) = p ^ k` for a prime `p`.
* `Nat.sum_range_totient_gcd_prime_pow`, `Nat.sum_range_totient_gcd_prime_pow_add`: the lower and
  the upper `k + 1` terms `φ(gcd(d, p ^ e / d))` of the divisor sum over `d ∣ p ^ e` each sum to
  `p ^ k`, for a prime `p` and `2 k ≤ e`.
* `Nat.strictMono_totient_pow_succ`: `φ(n ^ (k + 1))` strictly increases with `k` for `n > 1`.
* `Nat.totient_two_mul_le`: `φ(2n) ≤ n`.
* `Nat.Coprime.mul_div_totient_mul`: for coprime `m` and `n`,
  `m n / φ(m n) = (m / φ(m)) (n / φ(n))`.

## Provenance

The lemmas counting residues coprime to a divisor adapt the totient count in Xiangmiao Yin’s
[count of Cox representatives](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean#L1-L257).
-/

public section

namespace TauCeti.Nat

/-- For a prime `p`, the totient of `p ^ k` is one exactly when `k = 0`, or `p = 2` and `k = 1`. -/
theorem totient_prime_pow_eq_one_iff {p k : ℕ} (hp : p.Prime) :
    (p ^ k).totient = 1 ↔ k = 0 ∨ p = 2 ∧ k = 1 := by
  rw [Nat.totient_eq_one_iff, Nat.pow_eq_one, Nat.Prime.pow_eq_iff Nat.prime_two]
  simp [hp.ne_one]

/-- **The integers of totient at most two** are `0, 1, 2, 3, 4` and `6`. A prime factor `p ≥ 5`,
a factor `8` or `9`, or the factor `12` of `n` would contribute a divisor of `φ(n)` larger than
two. -/
theorem totient_le_two_iff {n : ℕ} :
    n.totient ≤ 2 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  -- Every divisor of `n` also has totient at most two.
  have hdvd : ∀ m, m ∣ n → m.totient ≤ 2 := fun m hm =>
    (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd hm)).trans h
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨b, k, hk3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.pos.ne' 3 (by norm_num)
  -- The part `k` prime to `6` is `1`: a prime factor `p` of it has `p - 1 ≤ 2`.
  obtain rfl : k = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hpk => ?_
    have h2 := hdvd p (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpk _) _)
    rw [Nat.totient_prime hp] at h2
    have hp2 := hp.two_le
    obtain rfl | rfl : p = 2 ∨ p = 3 := by omega
    · exact Nat.not_even_iff_odd.2 hm (even_iff_two_dvd.2 (Dvd.dvd.mul_left hpk _))
    · exact hk3 hpk
  have ha : a ≤ 2 := by
    by_contra! ha
    exact absurd (hdvd 8 (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 ha) _)) (by decide)
  have hb : b ≤ 1 := by
    by_contra! hb
    exact absurd (hdvd 9 (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hb) _) _))
      (by decide)
  interval_cases a <;> interval_cases b <;> revert h <;> decide

/-- The totient of `n` exceeds one exactly when `n > 2`: `φ(0) = 0` and `φ(1) = φ(2) = 1`, while
for `n > 2` the totient is positive and even. -/
theorem one_lt_totient_iff {n : ℕ} : 1 < n.totient ↔ 2 < n := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    interval_cases n <;> simp_all
  · obtain ⟨k, hk⟩ := Nat.totient_even h
    have := Nat.totient_pos.mpr (by omega : 0 < n)
    omega

/-- When `φ(m) ≤ 2`, the only residues modulo `m` prime to `m` are `1` and `-1`: by
`TauCeti.Nat.totient_le_two_iff`, `m` is one of `0, 1, 2, 3, 4, 6`. For `m = 0` the only `n` prime
to `m` is `n = 1`. -/
theorem mod_eq_one_or_eq_sub_one_of_totient_le_two {m n : ℕ} (hφ : m.totient ≤ 2)
    (hn : n.Coprime m) : n % m = 1 % m ∨ n % m = m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl (by rw [(Nat.coprime_zero_right n).mp hn])
  have hr : (n % m).Coprime m := (ZMod.coprime_mod_iff_coprime n m).mpr hn
  have hlt := Nat.mod_lt n hm
  generalize n % m = r at hr hlt ⊢
  rcases totient_le_two_iff.mp hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  all_goals interval_cases r <;> revert hr <;> decide

/-- Mathlib's Euler product formula `Nat.totient_mul_prod_primeFactors`,
`φ(n) ∏_{p ∣ n} p = n ∏_{p ∣ n} (p - 1)`, cast into a commutative ring, with each factor `p - 1`
taken in the ring. -/
theorem _root_.Nat.cast_totient_mul_prod_primeFactors {R : Type*} [CommRing R] (n : ℕ) :
    (n.totient : R) * ∏ p ∈ n.primeFactors, (p : R) =
      n * ∏ p ∈ n.primeFactors, ((p : R) - 1) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.totient_mul_prod_primeFactors n)
  push_cast at h
  rwa [Finset.prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)] at h

/-- The product of the Euler factors `(1 - p⁻¹)⁻¹` over the distinct primes `p` dividing `n` is
`n / φ(n)`. Mathlib's `Nat.totient_eq_mul_prod_factors` gives the reciprocal formula
`φ(n) = n ∏_{p ∣ n} (1 - p⁻¹)` in `ℚ`; this extends it to any field `K` in which `n` does not
vanish. If `φ(n)` vanishes in `K`, both sides are `0` by the convention `0⁻¹ = 0`. The proof casts
Mathlib's natural-number identity `Nat.totient_mul_prod_primeFactors` into `K`, as
`Nat.cast_totient_mul_prod_primeFactors`. -/
theorem prod_inv_one_sub_inv_eq_div_totient {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 - (p : K)⁻¹)⁻¹ = n / n.totient := by
  -- The primes of `n` do not vanish in `K`, since `n` does not.
  have hp : ∏ p ∈ n.primeFactors, (p : K) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast (Nat.prod_primeFactors_dvd n))
  have h : (n.totient : K) / n =
      (∏ p ∈ n.primeFactors, ((p : K) - 1)) / ∏ p ∈ n.primeFactors, (p : K) :=
    (div_eq_div_iff hn hp).2 (by rw [Nat.cast_totient_mul_prod_primeFactors, mul_comm])
  rw [← inv_div (n.totient : K), h, inv_div, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp' ↦ ?_
  rw [← one_div (p : K), one_sub_div (Finset.prod_ne_zero_iff.1 hp p hp'), inv_div]

end TauCeti.Nat

namespace Nat

/-- Multiplying `n` by a factor `k` supported on the primes of `n` multiplies its totient by `k`.
The formula includes `n = 0` and `k = 0`. For nonzero `n` and `k`, the subset hypothesis means
that `n * k` and `n` have the same prime factors, so Mathlib's Euler product formula
`Nat.totient_eq_div_primeFactors_mul` expands both totients over the same primes. -/
theorem totient_mul_of_primeFactors_subset {n k : ℕ} (h : k.primeFactors ⊆ n.primeFactors) :
    (n * k).totient = k * n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hs : (n * k).primeFactors = n.primeFactors := by
    rw [primeFactors_mul hn hk, Finset.union_eq_left.mpr h]
  calc (n * k).totient
      = k * n / (∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1) := by
        rw [totient_eq_div_primeFactors_mul, hs, mul_comm n k]
    _ = k * ((n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)) := by
        -- The product of the primes of `n` divides `n`.
        rw [Nat.mul_div_assoc k (prod_primeFactors_dvd n), mul_assoc]
    _ = k * n.totient := by rw [totient_eq_div_primeFactors_mul n]

/-- For squarefree `n`, `φ(n) = ∏_{p ∣ n} (p - 1)`: Mathlib's Euler product formula
`Nat.totient_eq_div_primeFactors_mul` with `n = ∏_{p ∣ n} p`. -/
theorem totient_eq_prod_primeFactors_sub_one {n : ℕ} (hn : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [totient_eq_div_primeFactors_mul, prod_primeFactors_of_squarefree hn,
    Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]

/-- The product formula for the totient of a squarefree number in a commutative ring. -/
theorem cast_totient_eq_prod_primeFactors_sub_one {R : Type*} [CommRing R] {n : ℕ}
    (hn : Squarefree n) : (n.totient : R) = ∏ p ∈ n.primeFactors, ((p : R) - 1) := by
  rw [totient_eq_prod_primeFactors_sub_one hn, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)

/-- `φ(ℓ ^ (m + 1)) = ℓ ^ m φ(ℓ)` for every `ℓ`, not only for primes as in Mathlib's
`Nat.totient_prime_pow_succ`. -/
theorem totient_pow_succ (ℓ m : ℕ) : (ℓ ^ (m + 1)).totient = ℓ ^ m * ℓ.totient := by
  rw [pow_succ', totient_mul_of_primeFactors_subset]
  cases m <;> simp [primeFactors_pow_succ]

/-- The totients of the positive powers of any `n > 1` are strictly increasing. -/
theorem strictMono_totient_pow_succ {n : ℕ} (hn : 1 < n) :
    StrictMono fun k : ℕ ↦ (n ^ (k + 1)).totient := by
  simp only [totient_pow_succ]
  exact (pow_right_strictMono₀ hn).mul_const (totient_pos.2 (zero_lt_one.trans hn))

/-- `φ(2n) ≤ n`: the integers below `2n` that are prime to `2n` are odd. -/
theorem totient_two_mul_le (n : ℕ) : (2 * n).totient ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | hn
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      rw [totient_two_mul_of_even ⟨j, rfl⟩, ← two_mul]
      have := ih j (by omega)
      omega
    · rw [totient_two_mul_of_odd hn]
      exact totient_le n

/-- For coprime `m` and `n`, `m n / φ(m n) = (m / φ(m)) (n / φ(n))` in a division semiring: the
quotient `n / φ(n)` is multiplicative on coprime arguments. If `φ(m)` or `φ(n)` vanishes in `K`,
both sides are `0` by the convention `x / 0 = 0`. -/
theorem Coprime.mul_div_totient_mul {K : Type*} [DivisionSemiring K] {m n : ℕ}
    (h : m.Coprime n) :
    ((m * n : ℕ) : K) / (m * n).totient = (m : K) / m.totient * ((n : K) / n.totient) := by
  rw [totient_mul h]
  push_cast
  exact (cast_commute _ _).mul_div_mul_comm (cast_commute _ _).inv_right₀

/-- Among the natural numbers below `k * g`, exactly `k * g.totient` are coprime to `g`. -/
theorem card_filter_range_coprime_mul (g k : ℕ) :
    ((Finset.range (k * g)).filter (g.Coprime ·)).card = k * g.totient := by
  rw [← Nat.count_eq_card_filter_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.count_add']
    simp only [Nat.coprime_add_self_right]
    rw [ih, Nat.count_eq_card_filter_range, ← Nat.totient_eq_card_coprime, Nat.succ_mul]

/-- If `g ∣ d`, there are `d / g * g.totient` numbers below `d` coprime to `g`. -/
theorem card_filter_range_coprime_of_dvd {g d : ℕ} (h : g ∣ d) :
    ((Finset.range d).filter (g.Coprime ·)).card = d / g * g.totient := by
  simpa only [Nat.div_mul_cancel h] using card_filter_range_coprime_mul g (d / g)

/-- The totients of the elements of `n.divisors`, listed in increasing order, sum to `n`. For
`n ≠ 0` these are the positive divisors of `n`; for `n = 0` the list is empty. -/
@[simp]
theorem sum_map_totient_sort_divisors (n : ℕ) : (n.divisors.sort.map Nat.totient).sum = n := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, ← Finset.sum_eq_multiset_sum,
    Nat.sum_totient]

/-- The totients of the powers `p ^ i`, `i ≤ k`, of a prime `p` sum to `p ^ k`: these powers are
the divisors of `p ^ k`. -/
theorem sum_range_totient_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (p ^ i).totient = p ^ k := by
  rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]

/-- For a prime `p`, the lower `k + 1` terms `φ(gcd(p ^ i, p ^ e / p ^ i))`, `i ≤ k`, sum to
`p ^ k` when `2 k ≤ e`: the term at `p ^ i` is `φ(p ^ i)`. -/
theorem sum_range_totient_gcd_prime_pow {p e k : ℕ} (hp : p.Prime) (hk : 2 * k ≤ e) :
    ∑ i ∈ Finset.range (k + 1), ((p ^ i).gcd (p ^ e / p ^ i)).totient = p ^ k := by
  rw [← sum_range_totient_prime_pow hp k]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range_succ_iff.1 hi
  rw [Nat.pow_div (by omega) hp.pos, Nat.gcd_eq_left (Nat.pow_dvd_pow p (by omega))]

/-- For a prime `p`, the upper `k + 1` terms `φ(gcd(p ^ (j + i), p ^ (j + k) / p ^ (j + i)))`,
`i ≤ k`, sum to `p ^ k` when `k ≤ j`: the term at `p ^ (j + i)` is `φ(p ^ (k - i))`. -/
theorem sum_range_totient_gcd_prime_pow_add {p j k : ℕ} (hp : p.Prime) (hkj : k ≤ j) :
    ∑ i ∈ Finset.range (k + 1), ((p ^ (j + i)).gcd (p ^ (j + k) / p ^ (j + i))).totient =
      p ^ k := by
  rw [← Finset.sum_range_reflect, ← sum_range_totient_prime_pow hp k]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range_succ_iff.1 hi
  rw [Nat.pow_div (by omega) hp.pos, Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))]
  congr 2
  omega

end Nat
