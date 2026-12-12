/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Data.Nat.Interval
import TauCeti.NumberTheory.AlmostPrime
import TauCeti.NumberTheory.ArithmeticFunction.Liouville

/-!
# Selberg's parity sequences

The two sequences `a_odd(n) = (1 - λ(n)) / 2` and `a_even(n) = (1 + λ(n)) / 2`, for `n > 0` and
with `λ` the Liouville function, are the indicators of an odd and of an even number of prime
factors counted with multiplicity. Their sums over the multiples of `d` up to `N` have the same
main term `⌊N / d⌋ / 2` and differ only through the Liouville partial sum
`λ(d) ∑_{m ≤ N / d} λ(m)`, so a sieve that sees only these sums up to a small error cannot
distinguish them. Yet after sifting by all primes below `z`, the even sequence retains only
`n = 1` when `N < z ^ 2`, and the odd sequence retains exactly the primes in `[z, N]` when
`N < z ^ 3`. This is Selberg's example for the parity problem.

## Main definitions

* `TauCeti.SieveApplications.oddParityWeight`, `TauCeti.SieveApplications.evenParityWeight`: the
  two sequences, as real arithmetic functions vanishing at `0`.

## Main results

* `TauCeti.SieveApplications.oddParityWeight_eq_ite`,
  `TauCeti.SieveApplications.evenParityWeight_eq_ite`: the weights are the indicators of odd and
  even `Ω(n)`, the first at every `n` and the second at `n ≠ 0`.
* `TauCeti.SieveApplications.oddParityWeight_add_evenParityWeight`: they sum to `1` at `n ≠ 0`.
* `TauCeti.SieveApplications.sum_Icc_filter_dvd_oddParityWeight`,
  `TauCeti.SieveApplications.sum_Icc_filter_dvd_evenParityWeight`: the sums over the multiples of
  `d` in `[1, N]` are `(⌊N / d⌋ ∓ λ(d) ∑_{m ≤ N / d} λ(m)) / 2`.
* `TauCeti.SieveApplications.evenParityWeight_eq_one_iff_of_lt_sq`,
  `TauCeti.SieveApplications.oddParityWeight_eq_one_iff_of_lt_cube`: for `n` with every prime
  factor at least `z`, the even weight is `1` only at `n = 1` if `n < z ^ 2`, and the odd weight
  is `1` exactly at the primes if `n < z ^ 3`.
* `TauCeti.SieveApplications.sum_Icc_filter_rough_evenParityWeight`,
  `TauCeti.SieveApplications.sum_Icc_filter_rough_oddParityWeight`: the sifted sums are `1` for
  `1 ≤ N < z ^ 2` and the number of primes in `[z, N]` for `N < z ^ 3`.

## References

* D. R. Heath-Brown, *Lectures on sieves*, arXiv:math/0209360, §4, pp. 24–26: the sequences
  `A⁺` (here the odd one) and `A⁻` (the even one), the count `#A±_d`, and estimate (4.2).
-/

public section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta

namespace TauCeti.SieveApplications

variable {n z N : ℕ}

/-- The odd parity sequence `a_odd = (ζ - λ) / 2`, that is `a_odd(n) = (1 - λ(n)) / 2` for `n ≠ 0`
and `a_odd(0) = 0`: the indicator of an odd number of prime factors counted with multiplicity. -/
noncomputable def oddParityWeight : ArithmeticFunction ℝ :=
  (1 / 2 : ℝ) • ((ζ : ArithmeticFunction ℝ) - (liouville : ArithmeticFunction ℝ))

/-- The even parity sequence `a_even = (ζ + λ) / 2`, that is `a_even(n) = (1 + λ(n)) / 2` for
`n ≠ 0` and `a_even(0) = 0`: the indicator of an even number of prime factors counted with
multiplicity. -/
noncomputable def evenParityWeight : ArithmeticFunction ℝ :=
  (1 / 2 : ℝ) • ((ζ : ArithmeticFunction ℝ) + (liouville : ArithmeticFunction ℝ))

/-- The defining equation of the odd parity sequence: `a_odd = (1 / 2) • (ζ - λ)`. -/
theorem oddParityWeight_def : oddParityWeight =
    (1 / 2 : ℝ) • ((ζ : ArithmeticFunction ℝ) - (liouville : ArithmeticFunction ℝ)) := (rfl)

/-- The defining equation of the even parity sequence: `a_even = (1 / 2) • (ζ + λ)`. -/
theorem evenParityWeight_def : evenParityWeight =
    (1 / 2 : ℝ) • ((ζ : ArithmeticFunction ℝ) + (liouville : ArithmeticFunction ℝ)) := (rfl)

/-- The odd parity weight at `n ≠ 0` in terms of the Liouville function. -/
theorem oddParityWeight_apply (hn : n ≠ 0) :
    oddParityWeight n = (1 - (liouville n : ℝ)) / 2 := by
  simp [oddParityWeight, zeta_apply_ne hn]
  ring

/-- The even parity weight at `n ≠ 0` in terms of the Liouville function. -/
theorem evenParityWeight_apply (hn : n ≠ 0) :
    evenParityWeight n = (1 + (liouville n : ℝ)) / 2 := by
  simp [evenParityWeight, zeta_apply_ne hn]
  ring

/-- The odd parity weight is `(1 - (-1) ^ Ω(n)) / 2`. This holds at `n = 0` as well, since
`Ω(0) = 0`. -/
theorem oddParityWeight_apply_eq_pow (n : ℕ) :
    oddParityWeight n = (1 - (-1 : ℝ) ^ Ω n) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [oddParityWeight_apply hn, liouville_apply hn]
  push_cast
  ring

/-- The even parity weight at `n ≠ 0` is `(1 + (-1) ^ Ω(n)) / 2`. -/
theorem evenParityWeight_apply_eq_pow (hn : n ≠ 0) :
    evenParityWeight n = (1 + (-1 : ℝ) ^ Ω n) / 2 := by
  rw [evenParityWeight_apply hn, liouville_apply hn]
  push_cast
  ring

/-- The odd parity weight is the indicator of `Ω(n)` being odd. This holds at `n = 0` as well,
since `Ω(0) = 0` is even and the weight of `0` is `0`. -/
@[simp]
theorem oddParityWeight_eq_ite (n : ℕ) :
    oddParityWeight n = if Odd (Ω n) then 1 else 0 := by
  rw [oddParityWeight_apply_eq_pow, neg_one_pow_eq_ite]
  simp only [← Nat.not_even_iff_odd]
  split_ifs <;> norm_num

/-- The even parity weight at `n ≠ 0` is the indicator of `Ω(n)` being even. At `n = 0` the weight
is `0` although `Ω(0) = 0` is even. -/
@[simp]
theorem evenParityWeight_eq_ite (hn : n ≠ 0) :
    evenParityWeight n = if Even (Ω n) then 1 else 0 := by
  rw [evenParityWeight_apply_eq_pow hn, neg_one_pow_eq_ite]
  split_ifs <;> norm_num

/-- The odd parity weight is `1` exactly when `Ω(n)` is odd. -/
@[simp↓]
theorem oddParityWeight_eq_one_iff : oddParityWeight n = 1 ↔ Odd (Ω n) := by
  rw [oddParityWeight_eq_ite]
  split_ifs with h <;> simp [h]

/-- The odd parity weight is `0` exactly when `Ω(n)` is even. -/
@[simp↓]
theorem oddParityWeight_eq_zero_iff : oddParityWeight n = 0 ↔ Even (Ω n) := by
  rw [oddParityWeight_eq_ite, ← Nat.not_odd_iff_even]
  split_ifs with h <;> simp [h]

/-- The even parity weight is `1` exactly when `n ≠ 0` and `Ω(n)` is even. -/
@[simp↓]
theorem evenParityWeight_eq_one_iff : evenParityWeight n = 1 ↔ n ≠ 0 ∧ Even (Ω n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [evenParityWeight_eq_ite hn]
  split_ifs with h <;> simp [h, hn]

/-- The even parity weight is `0` exactly when `n = 0` or `Ω(n)` is odd. -/
@[simp↓]
theorem evenParityWeight_eq_zero_iff : evenParityWeight n = 0 ↔ n = 0 ∨ Odd (Ω n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [evenParityWeight_eq_ite hn, ← Nat.not_even_iff_odd]
  split_ifs with h <;> simp [h, hn]

/-- At `n ≠ 0` the two parity weights sum to `1`. -/
theorem oddParityWeight_add_evenParityWeight (hn : n ≠ 0) :
    oddParityWeight n + evenParityWeight n = 1 := by
  rw [oddParityWeight_apply hn, evenParityWeight_apply hn]
  ring

/-- The two parity sequences add up to `ζ`, as arithmetic functions. -/
theorem oddParityWeight_add_evenParityWeight_eq_zeta :
    oddParityWeight + evenParityWeight = (ζ : ArithmeticFunction ℝ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [add_apply, oddParityWeight_add_evenParityWeight hn, natCoe_apply, zeta_apply_ne hn,
      Nat.cast_one]

/-- The difference of the even and the odd parity sequence is the Liouville function, as
arithmetic functions. -/
theorem evenParityWeight_sub_oddParityWeight_eq_liouville :
    evenParityWeight - oddParityWeight = (liouville : ArithmeticFunction ℝ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [sub_apply, evenParityWeight_apply hn, oddParityWeight_apply hn, intCoe_apply]
    ring

/-- The odd parity weight takes only the values `0` and `1`. -/
theorem oddParityWeight_eq_zero_or_eq_one (n : ℕ) :
    oddParityWeight n = 0 ∨ oddParityWeight n = 1 := by
  rw [oddParityWeight_eq_ite]
  exact (ite_eq_or_eq _ _ _).symm

/-- The even parity weight takes only the values `0` and `1`. -/
theorem evenParityWeight_eq_zero_or_eq_one (n : ℕ) :
    evenParityWeight n = 0 ∨ evenParityWeight n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl ArithmeticFunction.map_zero
  · rw [evenParityWeight_eq_ite hn]
    exact (ite_eq_or_eq _ _ _).symm

/-- The odd parity weight is nonnegative. -/
theorem oddParityWeight_nonneg (n : ℕ) : 0 ≤ oddParityWeight n := by
  rcases oddParityWeight_eq_zero_or_eq_one n with h | h <;> rw [h]
  exact zero_le_one

/-- The even parity weight is nonnegative. -/
theorem evenParityWeight_nonneg (n : ℕ) : 0 ≤ evenParityWeight n := by
  rcases evenParityWeight_eq_zero_or_eq_one n with h | h <;> rw [h]
  exact zero_le_one

/-- The sum over the multiples of `d` in `[1, N]` of `(1 + c λ(n)) / 2`, for a real coefficient
`c`: the common form of the divisor sums of the two parity sequences. -/
private theorem sum_Icc_filter_dvd_one_add_mul_liouville_div_two (c : ℝ) (d N : ℕ) :
    ∑ n ∈ Icc 1 N with d ∣ n, (1 + c * (liouville n : ℝ)) / 2 =
      (((N / d : ℕ) : ℝ) +
        c * ((liouville d : ℝ) * ∑ m ∈ Icc 1 (N / d), (liouville m : ℝ))) / 2 := by
  have hliou : ∑ n ∈ Icc 1 N with d ∣ n, (liouville n : ℝ) =
      (liouville d : ℝ) * ∑ m ∈ Icc 1 (N / d), (liouville m : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (sum_Icc_filter_dvd_liouville d N)
  have hcount : ∑ n ∈ Icc 1 N with d ∣ n, (1 : ℝ) = ((N / d : ℕ) : ℝ) := by
    rw [Nat.sum_Icc_filter_dvd_eq]
    simp
  rw [← sum_div, sum_add_distrib, ← mul_sum, hliou, hcount]

/-- **The divisor sums of the odd parity sequence.** The sum of the odd parity weight over the
multiples of `d` in `[1, N]` is `(⌊N / d⌋ - λ(d) ∑_{m ≤ N / d} λ(m)) / 2`. -/
theorem sum_Icc_filter_dvd_oddParityWeight (d N : ℕ) :
    ∑ n ∈ Icc 1 N with d ∣ n, oddParityWeight n =
      (((N / d : ℕ) : ℝ) - (liouville d : ℝ) * ∑ m ∈ Icc 1 (N / d), (liouville m : ℝ)) / 2 := by
  have hterm (n : ℕ) (hn : n ∈ (Icc 1 N).filter (d ∣ ·)) :
      oddParityWeight n = (1 + (-1 : ℝ) * (liouville n : ℝ)) / 2 := by
    rw [oddParityWeight_apply (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 (mem_filter.1 hn).1).1)]
    ring
  rw [sum_congr rfl hterm, sum_Icc_filter_dvd_one_add_mul_liouville_div_two]
  ring

/-- **The divisor sums of the even parity sequence.** The sum of the even parity weight over the
multiples of `d` in `[1, N]` is `(⌊N / d⌋ + λ(d) ∑_{m ≤ N / d} λ(m)) / 2`. -/
theorem sum_Icc_filter_dvd_evenParityWeight (d N : ℕ) :
    ∑ n ∈ Icc 1 N with d ∣ n, evenParityWeight n =
      (((N / d : ℕ) : ℝ) + (liouville d : ℝ) * ∑ m ∈ Icc 1 (N / d), (liouville m : ℝ)) / 2 := by
  have hterm (n : ℕ) (hn : n ∈ (Icc 1 N).filter (d ∣ ·)) :
      evenParityWeight n = (1 + (1 : ℝ) * (liouville n : ℝ)) / 2 := by
    rw [evenParityWeight_apply (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 (mem_filter.1 hn).1).1)]
    ring
  rw [sum_congr rfl hterm, sum_Icc_filter_dvd_one_add_mul_liouville_div_two]
  ring

/-- **The even survivor above the square root.** For `n < z ^ 2` all of whose prime factors are at
least `z`, the even parity weight is `1` exactly at `n = 1`. -/
theorem evenParityWeight_eq_one_iff_of_lt_sq (h : ∀ p ∈ n.primeFactors, z ≤ p)
    (hlt : n < z ^ 2) : evenParityWeight n = 1 ↔ n = 1 := by
  rw [evenParityWeight_eq_one_iff]
  constructor
  · rintro ⟨hn, k, hk⟩
    -- `n` has at most one prime factor, and an even number of them.
    have hΩ : Ω n ≤ 1 := (Nat.isAtMostAlmostPrime_of_lt_pow hn h hlt).2
    exact (cardFactors_eq_zero_iff_eq_zero_or_one.1 (by omega)).resolve_left hn
  · rintro rfl
    simp

/-- **The odd survivors above the cube root.** For `n < z ^ 3` all of whose prime factors are at
least `z`, the odd parity weight is `1` exactly when `n` is prime: such an `n` has at most two
prime factors. -/
theorem oddParityWeight_eq_one_iff_of_lt_cube (h : ∀ p ∈ n.primeFactors, z ≤ p)
    (hlt : n < z ^ 3) : oddParityWeight n = 1 ↔ n.Prime := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.not_prime_zero]
  have hΩ : Ω n ≤ 2 := (Nat.isAtMostAlmostPrime_of_lt_pow hn h hlt).2
  rw [oddParityWeight_eq_one_iff, ← cardFactors_eq_one_iff_prime]
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h1
    rw [h1]
    exact odd_one

/-- **The sifted sum of the even parity sequence above the square root.** If `1 ≤ N < z ^ 2`, the
sum of the even parity weight over the `n ≤ N` with every prime factor at least `z` is `1`: only
`n = 1` survives. -/
theorem sum_Icc_filter_rough_evenParityWeight (hN : 1 ≤ N) (hNz : N < z ^ 2) :
    ∑ n ∈ Icc 1 N with ∀ p ∈ n.primeFactors, z ≤ p, evenParityWeight n = 1 := by
  rw [sum_eq_single 1]
  · rw [evenParityWeight_eq_ite one_ne_zero, cardFactors_one, ite_eq_left Even.zero]
  · intro n hn hn1
    obtain ⟨hn, hrough⟩ := mem_filter.1 hn
    rcases evenParityWeight_eq_zero_or_eq_one n with h0 | h1
    · exact h0
    · exact absurd ((evenParityWeight_eq_one_iff_of_lt_sq hrough
        ((mem_Icc.1 hn).2.trans_lt hNz)).1 h1) hn1
  · intro h1
    exact absurd (mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hN⟩, by simp⟩) h1

/-- **The sifted sum of the odd parity sequence above the cube root.** If `N < z ^ 3`, the sum
of the odd parity weight over the `n ≤ N` with every prime factor at least `z` is the number of
primes in `[z, N]`. -/
theorem sum_Icc_filter_rough_oddParityWeight (hNz : N < z ^ 3) :
    ∑ n ∈ Icc 1 N with ∀ p ∈ n.primeFactors, z ≤ p, oddParityWeight n =
      #{p ∈ Icc z N | p.Prime} := by
  have hterm (n : ℕ) (hn : n ∈ (Icc 1 N).filter fun n ↦ ∀ p ∈ n.primeFactors, z ≤ p) :
      oddParityWeight n = if n.Prime then 1 else 0 := by
    obtain ⟨hn, hrough⟩ := mem_filter.1 hn
    have hiff := oddParityWeight_eq_one_iff_of_lt_cube hrough ((mem_Icc.1 hn).2.trans_lt hNz)
    split_ifs with hp
    · exact hiff.2 hp
    · exact (oddParityWeight_eq_zero_or_eq_one n).resolve_right fun h1 ↦ hp (hiff.1 h1)
  rw [sum_congr rfl hterm, sum_boole, filter_filter]
  congr 2
  ext p
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hpN⟩, hrough, hp⟩
    exact ⟨⟨hrough p (hp.mem_primeFactors_self), hpN⟩, hp⟩
  · rintro ⟨⟨hzp, hpN⟩, hp⟩
    refine ⟨⟨hp.one_le, hpN⟩, fun q hq ↦ ?_, hp⟩
    rw [hp.primeFactors, mem_singleton] at hq
    exact hq ▸ hzp

/-! ### Examples -/

/-- `1` has even weight `1` and odd weight `0`. -/
example : evenParityWeight 1 = 1 ∧ oddParityWeight 1 = 0 := by
  simp

/-- `4 = 2 ^ 2` has even parity, although it has only one distinct prime factor. -/
example : evenParityWeight 4 = 1 := by
  have h4 : Ω 4 = 2 := by decide +kernel
  rw [evenParityWeight_eq_ite (by norm_num), h4, ite_eq_left (by decide)]

/-- `12 = 2 ^ 2 * 3` has odd weight `1`, since `Ω(12) = 3`. -/
example : oddParityWeight 12 = 1 := by
  have h12 : Ω 12 = 3 := by decide +kernel
  rw [oddParityWeight_eq_ite, h12, ite_eq_left (by decide)]

/-- Zero has neither weight. -/
example : evenParityWeight 0 = 0 ∧ oddParityWeight 0 = 0 :=
  ⟨ArithmeticFunction.map_zero, ArithmeticFunction.map_zero⟩

end TauCeti.SieveApplications
