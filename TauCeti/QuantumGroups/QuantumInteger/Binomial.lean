/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Coeff

import TauCeti.Algebra.BigOperators.Finset.Range
import Mathlib.Tactic

/-!
# Symmetric quantum binomial coefficients

This file defines the symmetric quantum binomial coefficient `[n choose k]_q` in a field by the
Pascal recursion
`[n+1 choose k+1]_q = q^(n-k) [n choose k]_q + q^(-(k+1)) [n choose k+1]_q`,
with `[n choose 0]_q = 1` and `[0 choose k+1]_q = 0`, and proves the noncommutative
`q`-binomial theorem: if `q ≠ 0` and two elements of an algebra satisfy `y x = q² x y`, then
`(x + y)^n = ∑_k q^(k(n-k)) [n choose k]_q x^k y^(n-k)`.

The symmetric normalization makes `[n choose k]_q` invariant under `q ↦ q⁻¹`, and under
`k ↦ n - k` for `k ≤ n`. It gives `[n choose 1]_q = [n]_q` whenever `q - q⁻¹ ≠ 0`, so that the
quantum integer `[n]_q` is defined by a nonzero denominator, and it specializes to `Nat.choose`
at `q = 1`. The `q`-binomial theorem computes the coproducts of the powers of the root
generators of `U_q(sl₂)`.

Negating the parameter gives `[n choose k]_{-q} = (-1)^{k(n-k)} [n choose k]_q`.
This identity uses no division by quantum integers, so it includes roots of unity and
`q = ±1`; at `q = -1` it gives a signed ordinary binomial coefficient. These signs enter
comparisons of quantum divided-power relations at opposite parameters.

## Main definitions

* `TauCeti.quantumBinomial q n k`: the symmetric quantum binomial coefficient `[n choose k]_q`.

## Main results

* `TauCeti.quantumBinomial_succ_succ` and `TauCeti.quantumBinomial_succ_succ'`: the two Pascal
  rules, obtained from each other by `q ↦ q⁻¹`.
* `TauCeti.quantumBinomial_succ_right_eq`: the absorption identity
  `[n choose k + 1]_q [k + 1]_q = [n choose k]_q [n - k]_q`.
* `TauCeti.quantumBinomial_inv` and `TauCeti.quantumBinomial_symm`: invariance under `q ↦ q⁻¹`,
  and under `k ↦ n - k` for `k ≤ n`.
* `TauCeti.quantumBinomial_neg_left`: the sign change
  `[n choose k]_{-q} = (-1)^{k(n-k)} [n choose k]_q`.
* `TauCeti.quantumBinomial_one_right`: `[n choose 1]_q = [n]_q` when `q - q⁻¹ ≠ 0`.
* `TauCeti.quantumBinomial_one`: the classical specialization `[n choose k]_1 = n.choose k`.
* `TauCeti.add_pow_of_mul_eq_smul_mul`: the `q`-binomial theorem for `y x = q² x y` with
  `q ≠ 0`.
* `TauCeti.coeff_prod_range_one_add_C_mul_X`: Cauchy's binomial theorem in coefficient form, the
  coefficient of `X ^ k` in `∏_{j < n} (1 + q^(2j) X)` is `q^(k(n-1)) [n choose k]_q`.
* `TauCeti.sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add`: the alternating
  convolution `∑_a (-1)^a q^(a(k+1-n)) [n choose a]_q [a+m choose k]_q` for `q ≠ 0`, which
  vanishes for `k < n`.
* `TauCeti.sum_neg_one_pow_mul_zpow_mul_quantumBinomial` and
  `TauCeti.sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial`: the alternating `q`-binomial
  vanishing `∑_k (-1)^k q^(±k(n-1)) [n choose k]_q = 0` for `n ≠ 0` and `q ≠ 0`, from the case
  `k = m = 0` of the convolution.
* `TauCeti.sum_sum_neg_one_pow_mul_zpow_mul_quantumBinomial`: the double alternating sum
  `∑_(c, d ≤ r) (-1)^(c+d) q^(c-d) [r choose c]_q [r choose d]_q [n+c+d choose r]_q`, which
  vanishes for `r ≠ 0`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section IV.2, for Gaussian
  binomial coefficients and the `q`-binomial formula for `y x = q x y`.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, Chapter 0, for
  the symmetric normalization.
* G. Lusztig, *Introduction to Quantum Groups*, Sections 1.3 and 33.2, for the symmetric
  normalization and sign comparisons.
* V. Kac and P. Cheung, *Quantum Calculus*, Universitext, Chapter 5, for Gauss's (Cauchy's)
  binomial formula.
-/

public section

open Finset

namespace TauCeti

variable {K : Type*}

section

variable [CommSemiring K] [Inv K]

/-- The symmetric quantum binomial coefficient `[n choose k]_q`, defined by `[n choose 0]_q = 1`,
`[0 choose k+1]_q = 0` and the Pascal rule
`[n+1 choose k+1]_q = q^(n-k) [n choose k]_q + q^(-(k+1)) [n choose k+1]_q`. -/
def quantumBinomial (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    q ^ (n - k) * quantumBinomial q n k + q⁻¹ ^ (k + 1) * quantumBinomial q n (k + 1)

/-- `[n choose 0]_q = 1`. -/
@[simp] theorem quantumBinomial_zero_right (q : K) (n : ℕ) : quantumBinomial q n 0 = 1 := by
  cases n <;> simp [quantumBinomial]

/-- `[0 choose k + 1]_q = 0`. -/
theorem quantumBinomial_zero_succ (q : K) (k : ℕ) : quantumBinomial q 0 (k + 1) = 0 := by
  simp [quantumBinomial]

/-- The defining Pascal rule
`[n+1 choose k+1]_q = q^(n-k) [n choose k]_q + q^(-(k+1)) [n choose k+1]_q`. -/
theorem quantumBinomial_succ_succ (q : K) (n k : ℕ) :
    quantumBinomial q (n + 1) (k + 1) =
      q ^ (n - k) * quantumBinomial q n k + q⁻¹ ^ (k + 1) * quantumBinomial q n (k + 1) := by
  rw [quantumBinomial]

/-- `[n choose k]_q = 0` for `n < k`. -/
@[simp] theorem quantumBinomial_eq_zero_of_lt (q : K) {n k : ℕ} (h : n < k) :
    quantumBinomial q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
    exact quantumBinomial_zero_succ q k
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    rw [quantumBinomial_succ_succ, ih (by omega), ih (by omega)]
    simp

/-- `[n choose n]_q = 1`. -/
@[simp] theorem quantumBinomial_self (q : K) (n : ℕ) : quantumBinomial q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quantumBinomial_succ_succ, ih, quantumBinomial_eq_zero_of_lt q (Nat.lt_succ_self n)]
    simp

end

section

variable [Semifield K]

/-- The defining Pascal rule with integer exponents. This form holds for all indices,
including `k > n`, because the corresponding quantum binomial coefficients vanish. -/
theorem quantumBinomial_succ_succ_zpow (q : K) (n k : ℕ) :
    quantumBinomial q (n + 1) (k + 1) =
      q ^ ((n : ℤ) - k) * quantumBinomial q n k +
        q ^ (-((k : ℤ) + 1)) * quantumBinomial q n (k + 1) := by
  rw [quantumBinomial_succ_succ]
  congr 1
  · by_cases hk : k ≤ n
    · rw [← Nat.cast_sub hk, zpow_natCast]
    · simp [quantumBinomial_eq_zero_of_lt q (by omega : n < k)]
  · rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast, inv_pow]

/-- Over a semifield, the quantum binomial coefficients at `q = 1` are the ordinary
binomial coefficients. -/
@[simp] theorem quantumBinomial_one (n k : ℕ) :
    quantumBinomial (1 : K) n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [quantumBinomial_succ_succ, ih, Nat.choose_succ_succ]

open Polynomial in
/-- **Cauchy's binomial theorem**, in coefficient form: for `q ≠ 0`, the coefficient of `X ^ k`
in `∏_{j < n} (1 + q^(2j) X)` is `q^(k(n-1)) [n choose k]_q`. -/
theorem coeff_prod_range_one_add_C_mul_X {q : K} (hq : q ≠ 0) (n k : ℕ) :
    (∏ j ∈ range n, (1 + C ((q ^ 2) ^ j) * X)).coeff k =
      q ^ ((k : ℤ) * (n - 1)) * quantumBinomial q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [prod_range_succ, mul_one_add, coeff_add, mul_left_comm, coeff_C_mul]
    cases k with
    | zero => rw [coeff_mul_X_zero, ih]; simp
    | succ k =>
      have h₁ : q ^ (((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 1)) * q ^ ((n : ℤ) - k) =
          (q ^ 2) ^ n * q ^ ((k : ℤ) * (n - 1)) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        push_cast
        ring
      have h₂ : q ^ (((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 1)) * q ^ (-((k : ℤ) + 1)) =
          q ^ (((k + 1 : ℕ) : ℤ) * (n - 1)) := by
        rw [← zpow_add₀ hq]
        congr 1
        push_cast
        ring
      rw [coeff_mul_X, ih, ih, quantumBinomial_succ_succ_zpow]
      simp only [mul_add, ← mul_assoc, h₁, h₂]
      exact add_comm _ _

end

variable [Field K]

/-- `[n choose 1]_q = [n]_q` whenever the quantum integers are defined by a nonzero
denominator. -/
theorem quantumBinomial_one_right {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    quantumBinomial q n 1 = quantumInteger q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quantumBinomial_succ_succ, ih, Nat.cast_succ, quantumInteger_natCast_succ hq]
    simp only [Nat.sub_zero, quantumBinomial_zero_right, zero_add, pow_one]
    ring

/-- The absorption identity `[n choose k + 1]_q [k + 1]_q = [n choose k]_q [n - k]_q`. At a
generic parameter it determines `[n choose k]_q` from `[n choose 0]_q = 1`. -/
theorem quantumBinomial_succ_right_eq (q : K) (n k : ℕ) :
    quantumBinomial q n (k + 1) * quantumInteger q (k + 1) =
      quantumBinomial q n k * quantumInteger q (n - k) := by
  by_cases hq : q - q⁻¹ = 0
  · simp [quantumInteger_def, hq]
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [quantumBinomial_one_right hq, quantumInteger_one hq]
    | succ k =>
      rcases lt_or_ge k n with _ | hk
      swap
      · rw [quantumBinomial_eq_zero_of_lt q (by omega : n + 1 < k + 1 + 1)]
        rcases eq_or_lt_of_le hk with rfl | hk
        · simp
        · simp [quantumBinomial_eq_zero_of_lt q (by omega : n + 1 < k + 1)]
      -- Both sides reduce, by the induction hypothesis at `k` and `k + 1`, to multiples of
      -- `[n choose k + 1]_q`; the coefficients agree by the addition formula for `[n + 1]_q`.
      have ih₀ := ih k
      have ih₁ := ih (k + 1)
      have h₁ := quantumInteger_add q ((n : ℤ) - k) ((k : ℤ) + 1)
      have h₂ := quantumInteger_add q ((n : ℤ) - (k + 1)) ((k : ℤ) + 1 + 1)
      rw [show (n : ℤ) - k + (k + 1) = n + 1 by ring] at h₁
      rw [show (n : ℤ) - (k + 1) + (k + 1 + 1) = n + 1 by ring] at h₂
      rw [quantumBinomial_succ_succ_zpow, quantumBinomial_succ_succ_zpow]
      push_cast at ih₁ ⊢
      rw [show (n : ℤ) + 1 - (k + 1) = n - k by ring]
      linear_combination q ^ ((n : ℤ) - k) * ih₀ + q ^ (-((k : ℤ) + 1 + 1)) * ih₁ -
        quantumBinomial q n (k + 1) * (h₂ - h₁)

/-- The second Pascal rule
`[n+1 choose k+1]_q = q^(-(n-k)) [n choose k]_q + q^(k+1) [n choose k+1]_q`, the image of the
defining rule under `q ↦ q⁻¹`. -/
theorem quantumBinomial_succ_succ' (q : K) (n k : ℕ) :
    quantumBinomial q (n + 1) (k + 1) =
      q⁻¹ ^ (n - k) * quantumBinomial q n k + q ^ (k + 1) * quantumBinomial q n (k + 1) := by
  rw [quantumBinomial_succ_succ]
  rcases lt_or_ge n k with h | h
  · simp [quantumBinomial_eq_zero_of_lt q h,
      quantumBinomial_eq_zero_of_lt q (h.trans k.lt_succ_self)]
  by_cases hq : q - q⁻¹ = 0
  · rw [← sub_eq_zero.mp hq]
  have habs := congrArg ((q - q⁻¹) * ·) (quantumBinomial_succ_right_eq q n k)
  simp only [mul_left_comm (q - q⁻¹), ← Nat.cast_sub h, ← Nat.cast_add_one,
    sub_inv_mul_quantumInteger_natCast] at habs
  linear_combination -habs

/-- The quantum binomial coefficients are invariant under `q ↦ q⁻¹`. -/
@[simp] theorem quantumBinomial_inv (q : K) (n k : ℕ) :
    quantumBinomial q⁻¹ n k = quantumBinomial q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [quantumBinomial_succ_succ, ih, ih, inv_inv, quantumBinomial_succ_succ']

/-- Negating the parameter multiplies the symmetric quantum binomial by
`(-1)^(k * (n - k))`. This includes zero parameters and indices above the diagonal. -/
@[simp]
theorem quantumBinomial_neg_left (q : K) (n k : ℕ) :
    quantumBinomial (-q) n k = (-1 : K) ^ (k * (n - k)) * quantumBinomial q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge k n with hk | hk
      · have he : n - k = n - (k + 1) + 1 := by omega
        have h₁ : (-1 : K) ^ (n - k) * (-1) ^ (k * (n - k)) =
            (-1) ^ ((k + 1) * (n - k)) := by
          rw [← pow_add]
          congr 1
          ring
        have h₂ : (-1 : K) ^ (k + 1) * (-1) ^ ((k + 1) * (n - (k + 1))) =
            (-1) ^ ((k + 1) * (n - k)) := by
          rw [← pow_add, he]
          congr 1
          ring
        rw [quantumBinomial_succ_succ, quantumBinomial_succ_succ, ih, ih]
        simp only [inv_neg, neg_pow q, neg_pow q⁻¹, Nat.add_sub_add_right]
        calc
          _ = ((-1 : K) ^ (n - k) * (-1) ^ (k * (n - k))) *
                (q ^ (n - k) * quantumBinomial q n k) +
              ((-1 : K) ^ (k + 1) * (-1) ^ ((k + 1) * (n - (k + 1)))) *
                (q⁻¹ ^ (k + 1) * quantumBinomial q n (k + 1)) := by ring
          _ = _ := by rw [h₁, h₂]; ring
      · rcases eq_or_lt_of_le hk with rfl | hk
        · simp
        · simp [quantumBinomial_eq_zero_of_lt q (by omega : n + 1 < k + 1),
            quantumBinomial_eq_zero_of_lt (-q) (by omega : n + 1 < k + 1)]

/-- The symmetry `[n choose n - k]_q = [n choose k]_q` for `k ≤ n`. -/
theorem quantumBinomial_symm (q : K) {n k : ℕ} (h : k ≤ n) :
    quantumBinomial q n (n - k) = quantumBinomial q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hk
      · simp
      -- Expand the left side by the second Pascal rule and the right side by the first; the
      -- induction hypothesis at `k` and `k + 1` matches the two pairs of terms.
      have e₁ : n + 1 - (k + 1) = n - (k + 1) + 1 := by omega
      have e₂ : n - (n - (k + 1)) = k + 1 := by omega
      have e₃ : n - (k + 1) + 1 = n - k := by omega
      rw [e₁, quantumBinomial_succ_succ', quantumBinomial_succ_succ]
      simp only [e₂, e₃, ih hk, ih hk.le]
      ring

/-- The coefficient form of the defining Pascal rule used by the `q`-binomial theorem:
`q^(k(n-k)) [n choose k]_q q^(2(n-k)) + q^((k+1)(n-k-1)) [n choose k+1]_q` equals
`q^((k+1)(n-k)) [n+1 choose k+1]_q` for `k ≤ n`. -/
private theorem pow_mul_quantumBinomial_add_pow_mul_quantumBinomial {q : K} (hq : q ≠ 0)
    {n k : ℕ} (hk : k ≤ n) :
    q ^ (k * (n - k)) * quantumBinomial q n k * (q ^ 2) ^ (n - k) +
        q ^ ((k + 1) * (n - (k + 1))) * quantumBinomial q n (k + 1) =
      q ^ ((k + 1) * (n - k)) * quantumBinomial q (n + 1) (k + 1) := by
  rw [quantumBinomial_succ_succ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases m with _ | j
  · simp
  have e₁ : k + (j + 1) - k = j + 1 := by omega
  have e₂ : k + (j + 1) - (k + 1) = j := by omega
  have hinv : q ^ (k + 1) * q⁻¹ ^ (k + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  simp only [e₁, e₂]
  linear_combination (-(q ^ ((k + 1) * j) * quantumBinomial q (k + (j + 1)) (k + 1))) * hinv

/-- The **`q`-binomial theorem**: if `y x = q² x y` for a nonzero scalar `q`, then
`(x + y)^n = ∑_k q^(k(n-k)) [n choose k]_q x^k y^(n-k)`. -/
theorem add_pow_of_mul_eq_smul_mul {A : Type*} [Semiring A] [Algebra K A] {q : K} (hq : q ≠ 0)
    {x y : A} (h : y * x = q ^ 2 • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ range (n + 1),
      (q ^ (k * (n - k)) * quantumBinomial q n k) • (x ^ k * y ^ (n - k)) := by
  -- Moving `x` to the left across `y ^ m` produces the factor `(q ^ 2) ^ m`.
  have hpow (m : ℕ) : y ^ m * x = (q ^ 2) ^ m • (x * y ^ m) := by
    have hxy : SemiconjBy x (q ^ 2 • y) y := by rw [SemiconjBy, mul_smul_comm, h]
    rw [← (hxy.pow_right m).eq, smul_pow, mul_smul_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    -- Multiply the expansion of `(x + y)^n` on the right by `x + y`.
    have hterm : ∀ k ∈ range (n + 1),
        (q ^ (k * (n - k)) * quantumBinomial q n k) • (x ^ k * y ^ (n - k)) * (x + y) =
          (q ^ (k * (n - k)) * quantumBinomial q n k * (q ^ 2) ^ (n - k)) •
              (x ^ (k + 1) * y ^ (n - k)) +
            (q ^ (k * (n - k)) * quantumBinomial q n k) • (x ^ k * y ^ (n + 1 - k)) := by
      intro k hk
      rw [show n + 1 - k = n - k + 1 by have := mem_range.mp hk; omega]
      simp only [smul_mul_assoc, mul_add, mul_assoc, hpow, mul_smul_comm, smul_smul, pow_succ]
    -- Regroup the target sum as the shifted first sum plus the second sum, matching
    -- coefficients by the Pascal rule; the last term of the second sum vanishes.
    rw [pow_succ, ih, sum_mul, sum_congr rfl hterm, sum_range_succ_eq_sum_range_add (n := n + 1)
      (g := fun k => (q ^ (k * (n - k)) * quantumBinomial q n k) • (x ^ k * y ^ (n + 1 - k)))
      (h := fun k => (q ^ (k * (n - k)) * quantumBinomial q n k * (q ^ 2) ^ (n - k)) •
        (x ^ (k + 1) * y ^ (n - k)))]
    · simp [add_comm]
    · simp
    · -- The two contributions to index `k + 1` combine by the Pascal rule.
      intro k hk
      rw [Nat.add_sub_add_right, ← add_smul,
        ← pow_mul_quantumBinomial_add_pow_mul_quantumBinomial hq (Nat.lt_succ_iff.mp hk), add_comm]

/-- The Pascal rule applied to the term `a + 1` of
`sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add` at `n + 1`, for `q ≠ 0` and
`a ≤ n`. -/
private lemma alternating_step {q : K} (hq : q ≠ 0) (k m : ℕ) {n a : ℕ}
    (ha : a ≤ n) :
    (-1 : K) ^ (a + 1) * q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - (n + 1 : ℕ))) *
        quantumBinomial q (n + 1) (a + 1) * quantumBinomial q (a + 1 + m) k =
      (-1 : K) ^ (a + 1) * q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - n)) *
          quantumBinomial q n (a + 1) * quantumBinomial q (a + 1 + m) k -
        q ^ ((k : ℤ) - 2 * n) * ((-1 : K) ^ a * q ^ ((a : ℤ) * (k + 1 - n)) *
          quantumBinomial q n a * quantumBinomial q (a + (m + 1)) k) := by
  have h₁ : q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - (n + 1 : ℕ))) * q⁻¹ ^ (n - a) =
      q ^ ((k : ℤ) - 2 * n) * q ^ ((a : ℤ) * (k + 1 - n)) := by
    rw [inv_pow, ← zpow_natCast q (n - a), ← zpow_neg, ← zpow_add₀ hq, ← zpow_add₀ hq,
      Nat.cast_sub ha]
    exact congrArg (q ^ ·) (by push_cast; ring)
  have h₂ : q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - (n + 1 : ℕ))) * q ^ (a + 1) =
      q ^ (((a + 1 : ℕ) : ℤ) * (k + 1 - n)) := by
    rw [← zpow_natCast q (a + 1), ← zpow_add₀ hq]
    exact congrArg (q ^ ·) (by push_cast; ring)
  rw [quantumBinomial_succ_succ', show a + (m + 1) = a + 1 + m by omega, pow_succ (-1 : K)]
  linear_combination (-1 : K) ^ a * -1 * quantumBinomial q (a + 1 + m) k *
    (quantumBinomial q n a * h₁ + quantumBinomial q n (a + 1) * h₂)

/-- An alternating convolution of quantum binomial coefficients. For `q ≠ 0`,
`∑_(a ≤ n) (-1)^a q^(a(k+1-n)) [n choose a]_q [a+m choose k]_q` is
`(-1)^n q^(n(m+1)) [m choose k-n]_q` for `n ≤ k`, and `0` for `k < n`. -/
theorem sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add {q : K}
    (hq : q ≠ 0) (n k m : ℕ) :
    ∑ a ∈ range (n + 1), (-1 : K) ^ a * q ^ ((a : ℤ) * (k + 1 - n)) * quantumBinomial q n a *
        quantumBinomial q (a + m) k =
      if n ≤ k then (-1) ^ n * q ^ (n * (m + 1)) * quantumBinomial q m (k - n) else 0 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hlast := sum_range_succ (fun a : ℕ => (-1 : K) ^ a * q ^ ((a : ℤ) * (k + 1 - n)) *
      quantumBinomial q n a * quantumBinomial q (a + m) k) (n + 1)
    rw [quantumBinomial_eq_zero_of_lt q n.lt_succ_self, mul_zero, zero_mul, add_zero, ih,
      sum_range_succ'] at hlast
    rw [sum_range_succ', sum_congr rfl fun a ha =>
        alternating_step hq k m (Nat.lt_succ_iff.mp (mem_range.mp ha)),
      sum_sub_distrib, ← mul_sum, ih (m + 1), sub_add_eq_add_sub]
    simp only [Nat.cast_zero, zero_mul, quantumBinomial_zero_right] at hlast ⊢
    rw [hlast]
    rcases lt_trichotomy n k with h | rfl | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [ite_eq_left h.le, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h),
        show j + (n + 1) - n = j + 1 by omega, Nat.add_sub_cancel, quantumBinomial_succ_succ_zpow]
      have h₁ : q ^ (((j + (n + 1) : ℕ) : ℤ) - 2 * n) * q ^ (n * (m + 1 + 1)) *
          q ^ (-((j : ℤ) + 1)) = q ^ (n * (m + 1)) := by
        rw [← zpow_natCast q (n * (m + 1 + 1)), ← zpow_natCast q (n * (m + 1)), ← zpow_add₀ hq,
          ← zpow_add₀ hq]
        exact congrArg (q ^ ·) (by push_cast; ring)
      have h₂ : q ^ (((j + (n + 1) : ℕ) : ℤ) - 2 * n) * q ^ (n * (m + 1 + 1)) *
          q ^ ((m : ℤ) - j) = q ^ ((n + 1) * (m + 1)) := by
        rw [← zpow_natCast q (n * (m + 1 + 1)), ← zpow_natCast q ((n + 1) * (m + 1)),
          ← zpow_add₀ hq, ← zpow_add₀ hq]
        exact congrArg (q ^ ·) (by push_cast; ring)
      rw [pow_succ (-1 : K) n]
      linear_combination -((-1 : K) ^ n * quantumBinomial q m (j + 1)) * h₁ -
        (-1 : K) ^ n * quantumBinomial q m j * h₂
    · have h₁ : q ^ ((n : ℤ) - 2 * n) * q ^ (n * (m + 1 + 1)) = q ^ (n * (m + 1)) := by
        rw [← zpow_natCast q (n * (m + 1 + 1)), ← zpow_natCast q (n * (m + 1)), ← zpow_add₀ hq]
        exact congrArg (q ^ ·) (by push_cast; ring)
      simp only [le_refl, ite_true, Nat.sub_self, quantumBinomial_zero_right, mul_one,
        show ¬n + 1 ≤ n by omega, ite_false]
      linear_combination -(-1 : K) ^ n * h₁
    · simp [show ¬n ≤ k by omega, show ¬n + 1 ≤ k by omega]

/-- The alternating `q`-binomial identity
`∑ k ∈ range (n + 1), (-1)^k q^(k(1 - n)) [n choose k]_q = 0` for `n ≠ 0` and `q ≠ 0`. -/
theorem sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial {q : K} (hq : q ≠ 0) {n : ℕ}
    (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1),
      (-1 : K) ^ k * q ^ ((k : ℤ) * (1 - (n : ℤ))) * quantumBinomial q n k = 0 := by
  simpa [hn] using
    sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add hq n 0 0

/-- The `q ↦ q⁻¹` companion of `sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial`:
`∑ k ∈ range (n + 1), (-1)^k q^(k(n - 1)) [n choose k]_q = 0` for `n ≠ 0` and `q ≠ 0`. -/
theorem sum_neg_one_pow_mul_zpow_mul_quantumBinomial {q : K} (hq : q ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1),
      (-1 : K) ^ k * q ^ ((k : ℤ) * ((n : ℤ) - 1)) * quantumBinomial q n k = 0 := by
  refine (sum_congr rfl fun k _ => ?_).trans
    (sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial (inv_ne_zero hq) hn)
  rw [quantumBinomial_inv, inv_zpow, ← zpow_neg]
  exact congrArg (fun e => (-1 : K) ^ k * q ^ e * quantumBinomial q n k) (by ring)

/-- For `q ≠ 0` and natural numbers `n` and `r`, the double alternating sum
`∑_(c, d ≤ r) (-1)^(c+d) q^(c-d) [r choose c]_q [r choose d]_q [n+c+d choose r]_q` is `1` for
`r = 0` and `0` for `r ≠ 0`. -/
theorem sum_sum_neg_one_pow_mul_zpow_mul_quantumBinomial {q : K} (hq : q ≠ 0) (n r : ℕ) :
    ∑ c ∈ range (r + 1), ∑ d ∈ range (r + 1), (-1 : K) ^ (c + d) * q ^ ((c : ℤ) - d) *
      quantumBinomial q r c * quantumBinomial q r d * quantumBinomial q (n + c + d) r =
        if r = 0 then 1 else 0 := by
  -- The sum over `d` is the convolution at `q⁻¹`; the sum over `c` is then the alternating sum.
  have hd (c : ℕ) : ∑ d ∈ range (r + 1), (-1 : K) ^ d * q ^ (-(d : ℤ)) * quantumBinomial q r d *
      quantumBinomial q (n + c + d) r = (-1) ^ r * q ^ (-((r * (n + c + 1) : ℕ) : ℤ)) := by
    have h := sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add
      (inv_ne_zero hq) r r (n + c)
    simp only [quantumBinomial_inv, le_refl, ite_true, Nat.sub_self, quantumBinomial_zero_right,
      mul_one, add_sub_cancel_left, inv_zpow', inv_pow] at h
    rw [zpow_neg, zpow_natCast, ← h]
    exact sum_congr rfl fun d _ => by rw [add_comm d]
  trans (-1) ^ r * q ^ (-((r * (n + 1) : ℕ) : ℤ)) *
    ∑ c ∈ range (r + 1), (-1 : K) ^ c * q ^ ((c : ℤ) * (1 - (r : ℤ))) * quantumBinomial q r c
  · rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have hexp : q ^ (c : ℤ) * q ^ (-((r * (n + c + 1) : ℕ) : ℤ)) =
        q ^ (-((r * (n + 1) : ℕ) : ℤ)) * q ^ ((c : ℤ) * (1 - (r : ℤ))) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]
      exact congrArg (q ^ ·) (by push_cast; ring)
    trans (-1 : K) ^ c * q ^ (c : ℤ) * quantumBinomial q r c *
      ((-1) ^ r * q ^ (-((r * (n + c + 1) : ℕ) : ℤ)))
    · rw [← hd c, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [pow_add, sub_eq_add_neg, zpow_add₀ hq]
      ring
    · linear_combination (-1 : K) ^ c * (-1) ^ r * quantumBinomial q r c * hexp
  · split_ifs with hr
    · subst hr
      simp
    · rw [sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial hq hr, mul_zero]

end TauCeti
