/-
Copyright (c) 2026 The PrimeNumberTheoremAnd and Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PrimeNumberTheoremAnd contributors, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.Divisors

/-!
# Convolution powers of the arithmetic zeta function

The Dirichlet-convolution powers of `ArithmeticFunction.zeta` are the fixed-order divisor
functions. Their prime-power coefficients are binomial coefficients, and these coefficients
are bounded by powers of the ordinary divisor count. The analytic subpower estimate is in
`TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds`.

The distinct-prime-factor powers are bounded by the corresponding divisor coefficients,
`2 ^ ω n ≤ n` for `n ≠ 0`, and the fourth divisor coefficient dominates the squared ordinary
divisor count. Since `2 ^ ω n ≤ σ₀ n ≤ 2 √n`, also `2 ^ ω n ≤ 2 * Nat.sqrt n` for `n ≠ 0`.
More generally `τ(n) ^ j ≤ (ζ ^ (2 ^ j)) n` for `n ≠ 0` and every `j`
(`ArithmeticFunction.card_divisors_pow_le_zeta_pow`), by induction on `j` from the
submultiplicativity `τ(d e) ≤ τ(d) τ(e)` (`Nat.card_divisors_mul_le`).

The value `(ζ ^ k) n` is the number of ordered factorizations of `n` into `k` factors
(`ArithmeticFunction.card_finMulAntidiag`). Summing over `n ≤ N` counts the `k`-tuples of positive
integers with product at most `N`
(`ArithmeticFunction.card_piFinset_Icc_filter_prod_le_eq_sum_zeta_pow`).

The prime-power argument is adapted from `d_apply_prime_pow` in
[Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*][PNT].

The squared-divisor comparison is the statement of `ramanujan_tau_sq_le_zeta_pow_four` in
[Prime Number Theorem and More][PNT-square]; it is proved here as the case `j = 2` of the general
comparison.

[PNT-square]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/3d28926f52e7cfcb2f872dcff7c6a5266579f7e5/PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean#L622-L654

[PNT]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/88c889477b094e54ea4775cfbfd89c14a52791fe/PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean#L361-L370
-/

public section

namespace ArithmeticFunction

open Finset Nat
open scoped zeta

/-- The prime-power coefficient of the `(k + 1)`-fold divisor function. -/
theorem zeta_pow_succ_apply_prime_pow (k a : ℕ) {p : ℕ} (hp : p.Prime) :
    (ζ ^ (k + 1)) (p ^ a) = (a + k).choose k := by
  induction k generalizing a with
  | zero => simp [hp.ne_zero]
  | succ k ih =>
    rw [pow_succ, mul_zeta_apply, sum_divisors_prime_pow hp]
    simp_rw [ih]
    simpa [add_assoc, add_left_comm, add_comm] using sum_range_add_choose a k

/-- Fixed-order divisor coefficients are bounded by powers of the ordinary divisor count. -/
theorem zeta_pow_succ_apply_le_card_divisors_pow (k n : ℕ) :
    (ζ ^ (k + 1)) n ≤ n.divisors.card ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmult : (ζ ^ (k + 1) : ArithmeticFunction ℕ).IsMultiplicative :=
    isMultiplicative_zeta.pow
  rw [hmult.multiplicative_factorization _ hn, prod_factorization_eq_prod_primeFactors,
    Nat.card_divisors hn, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  rw [zeta_pow_succ_apply_prime_pow k _ (prime_of_mem_primeFactors hp)]
  exact Nat.choose_add_le_add_one_pow _ _

/-- For every `k` and every `n`, the `k`-fold divisor function is bounded by the `k`-th power of
the ordinary divisor count: `(ζ ^ k) n ≤ τ(n) ^ k`. -/
theorem zeta_pow_apply_le_card_divisors_pow (k n : ℕ) :
    (ζ ^ k : ArithmeticFunction ℕ) n ≤ n.divisors.card ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain _ | k := k
  · rw [pow_zero, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  exact (zeta_pow_succ_apply_le_card_divisors_pow k n).trans
    (Nat.pow_le_pow_right (card_pos.2 (nonempty_divisors.2 hn)) k.le_succ)

open scoped omega sigma

/-- Distinct-prime-factor powers are bounded by fixed-order divisor coefficients. -/
theorem pow_cardDistinctFactors_le_zeta_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    k ^ ω n ≤ (ζ ^ k : ArithmeticFunction ℕ) n := by
  rw [isMultiplicative_zeta.pow.multiplicative_factorization _ hn,
    prod_factorization_eq_prod_primeFactors, cardDistinctFactors_eq_card_primeFactors]
  -- Each prime power `p ^ a` dividing `n` exactly has `a ≥ 1`, so its coefficient is at least `k`.
  refine pow_card_le_prod _ _ _ fun p hp ↦ ?_
  obtain _ | k := k
  · exact Nat.zero_le _
  have hpp := prime_of_mem_primeFactors hp
  rw [zeta_pow_succ_apply_prime_pow k _ hpp, ← Nat.choose_succ_self_right k]
  exact Nat.choose_le_choose k
    (Nat.lt_add_of_pos_left (hpp.factorization_pos_of_dvd hn (dvd_of_mem_primeFactors hp)))

/-- A positive integer has at most `log₂ n` distinct prime factors: `2 ^ ω n ≤ n`, since each
distinct prime factor is at least `2` and their product divides `n`. -/
theorem two_pow_cardDistinctFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ ω n ≤ n := by
  rw [cardDistinctFactors_eq_card_primeFactors]
  exact (pow_card_le_prod _ _ _ fun p hp ↦ (prime_of_mem_primeFactors hp).two_le).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (prod_primeFactors_dvd n))

/-- A positive integer has at least `2 ^ ω n` divisors: `2 ^ ω n ≤ σ₀ n`. -/
theorem two_pow_cardDistinctFactors_le_sigma_zero {n : ℕ} (hn : n ≠ 0) : 2 ^ ω n ≤ σ 0 n := by
  simpa [sigma_zero_apply] using
    (pow_cardDistinctFactors_le_zeta_pow 2 hn).trans (zeta_pow_succ_apply_le_card_divisors_pow 1 n)

/-- `2 ^ ω n ≤ 2 √n` for `n ≠ 0`, since `n` has at least `2 ^ ω n` and at most `2 √n` divisors. -/
theorem two_pow_cardDistinctFactors_le_two_mul_sqrt {n : ℕ} (hn : n ≠ 0) :
    2 ^ ω n ≤ 2 * n.sqrt :=
  (two_pow_cardDistinctFactors_le_sigma_zero hn).trans <|
    (sigma_zero_apply n).trans_le (Nat.card_divisors_le_two_mul_sqrt n)

/-- For `n ≠ 0`, the `j`-th power of the number of divisors of `n` is at most the value at `n` of
the `2 ^ j`-fold Dirichlet convolution power of `ζ`. For `j = 1` this is the equality
`σ₀ = ζ * ζ`. -/
theorem card_divisors_pow_le_zeta_pow (j : ℕ) {n : ℕ} (hn : n ≠ 0) :
    #n.divisors ^ j ≤ (ζ ^ 2 ^ j : ArithmeticFunction ℕ) n := by
  induction j generalizing n with
  | zero => simp [zeta_apply_ne hn]
  | succ j ih =>
    have hsum : #n.divisors ^ (j + 1) = ∑ _d ∈ n.divisors, #n.divisors ^ j := by
      rw [sum_const, smul_eq_mul, pow_succ']
    rw [pow_succ 2 j, pow_mul, sq, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun a b ↦ (ζ ^ 2 ^ j) a * (ζ ^ 2 ^ j) b, hsum]
    refine sum_le_sum fun d hd ↦ ?_
    -- Write `n = d * e`; then `τ(d e) ^ j ≤ τ(d) ^ j τ(e) ^ j`.
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hd
    rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero (left_ne_zero_of_mul hn))]
    exact ((Nat.pow_le_pow_left (Nat.card_divisors_mul_le d e) j).trans_eq (mul_pow _ _ j)).trans
      (Nat.mul_le_mul (ih (left_ne_zero_of_mul hn)) (ih (right_ne_zero_of_mul hn)))

/-- The fourth fixed-order divisor coefficient dominates the squared divisor count: the case
`j = 2` of `card_divisors_pow_le_zeta_pow`, valid also at `n = 0`, where both sides are `0`. -/
theorem sigma_zero_sq_le_zeta_pow_four (n : ℕ) :
    (sigma 0 n) ^ 2 ≤ (ζ ^ 4 : ArithmeticFunction ℕ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa [sigma_zero_apply] using card_divisors_pow_le_zeta_pow 2 hn

/-! ### Ordered factorizations -/

/-- The number of ordered factorizations of `n` into `k` factors is `(ζ ^ k) n`. -/
theorem card_finMulAntidiag (k n : ℕ) : #(Nat.finMulAntidiag k n) = (ζ ^ k) n := by
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 1 with rfl | hn
    · simp [Nat.finMulAntidiag_one]
    · simp [Nat.finMulAntidiag_zero_left hn, one_apply_ne hn]
  | succ k ih =>
    -- Split off the first factor `a 0`.
    rw [_root_.pow_succ', ArithmeticFunction.mul_apply,
      card_eq_sum_card_fiberwise (t := n.divisorsAntidiagonal)
        (f := fun a ↦ (a 0, ∏ i : Fin k, a i.succ)) fun a ha ↦ by
        simpa [Fin.prod_univ_succ] using ha]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpn, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    obtain ⟨h1, h2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    rw [zeta_apply_ne h1, one_mul, ← ih]
    refine card_nbij' Fin.tail (fun b ↦ Fin.cons p.1 b) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
      (fun a ha ↦ ?_) fun b _ ↦ Fin.tail_cons (α := fun _ ↦ ℕ) p.1 b
    · have ha2 := (mem_filter.mp ha).2
      exact Nat.mem_finMulAntidiag.mpr ⟨congrArg Prod.snd ha2, h2⟩
    · have hb1 := (Nat.mem_finMulAntidiag.mp hb).1
      refine mem_filter.mpr ⟨Nat.mem_finMulAntidiag.mpr ⟨?_, hn⟩, ?_⟩
      · simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hb1] using hpn
      · simp only [Fin.cons_zero, Fin.cons_succ, hb1]
    · rw [← congrArg Prod.fst (mem_filter.mp ha).2]
      exact Fin.cons_self_tail a

/-- The number of `k`-tuples of positive integers with product at most `N` is the sum of
`(ζ ^ k) n` over `0 < n ≤ N`. -/
theorem card_piFinset_Icc_filter_prod_le_eq_sum_zeta_pow (k N : ℕ) :
    #{a ∈ Fintype.piFinset fun _ : Fin k ↦ Icc 1 N | ∏ i, a i ≤ N} =
      ∑ n ∈ Ioc 0 N, (ζ ^ k) n := by
  rw [card_eq_sum_card_fiberwise (t := Ioc 0 N) (f := fun a ↦ ∏ i, a i) fun a ha ↦ by
    simp only [coe_filter, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq] at ha
    exact mem_coe.mpr (mem_Ioc.mpr ⟨prod_pos fun i _ ↦ (ha.1 i).1, ha.2⟩)]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
  rw [← card_finMulAntidiag]
  congr 1
  ext a
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, Nat.mem_finMulAntidiag]
  refine ⟨fun h ↦ ⟨h.2, hn0.ne'⟩, fun h ↦ ⟨⟨fun i ↦ ?_, h.1.trans_le hnN⟩, h.1⟩⟩
  have hi := Nat.dvd_of_mem_finMulAntidiag (Nat.mem_finMulAntidiag.mpr h) i
  exact ⟨Nat.pos_of_dvd_of_pos hi hn0, (Nat.le_of_dvd hn0 hi).trans hnN⟩

end ArithmeticFunction
