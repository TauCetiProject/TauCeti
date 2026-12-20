/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.NumberTheory.EulerPolynomials.Bernoulli
public import TauCeti.NumberTheory.EulerPolynomials.EulerNumbers
import TauCeti.NumberTheory.Bernoulli.Polynomials
import TauCeti.NumberTheory.ZetaValues

/-!
# Euler numbers and Bernoulli numbers

The signed Euler numbers `𝐄ₙ` (`TauCeti.eulerNumber`) and the Bernoulli numbers `Bₙ` (with
`B₁ = -1/2`) determine each other by finite sums, and together give the values of the Bernoulli
polynomials at `1/4`.

For the value at `1/4`, the multiplication theorem of the Bernoulli polynomials at `m = 2` gives
`Bₙ(1/4) + Bₙ(3/4)` and the expression of the Euler polynomials through the Bernoulli polynomials
gives `Bₙ(3/4) - Bₙ(1/4)`. The two sums are the expansions of the Euler polynomials at `0` and at
`1/2`, evaluated at `1/2` and at `0` respectively. Every identity is over `ℚ`.

## Main statements

* `Polynomial.euler_eval_zero_of_even`: `Eₙ(0) = 0` for even `n ≠ 0`.
* `TauCeti.bernoulli_eval_inv_four`: `Bₙ(1/4) = -((2ⁿ - 2) Bₙ + n 𝐄_{n-1})/4ⁿ` for every `n`
  (DLMF 24.4.31).
* `TauCeti.bernoulli_eval_inv_four_of_odd`: `Bₙ(1/4) = -n 𝐄_{n-1}/4ⁿ` for odd `n`.
* `TauCeti.eulerNumber_eq_sum_euler_eval_zero`: `𝐄ₙ = ∑_{k ≤ n} (n choose k) 2ᵏ Eₖ(0)`.
* `TauCeti.eulerNumber_two_mul_eq_sum_bernoulli`: `𝐄_{2n}` as a sum over `B₂, B₄, …, B_{2n}`
  (DLMF 24.4.17).
* `TauCeti.bernoulli_two_mul_eq_sum_eulerNumber`: for `n ≠ 0`, `B_{2n}` as a sum over
  `𝐄₀, 𝐄₂, …, 𝐄_{2n-2}` (DLMF 24.4.15).

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.4.15, 24.4.17 and 24.4.31, p. 590.
-/

public section

open Finset

/-- The Euler polynomials of even nonzero degree vanish at `0`. -/
theorem Polynomial.euler_eval_zero_of_even {n : ℕ} (hn : Even n) (h0 : n ≠ 0) :
    (euler n).eval 0 = 0 := by
  rw [euler_eval_zero, bernoulli_eq_zero_of_odd hn.add_one (by omega), mul_zero]

namespace TauCeti

open Polynomial (euler euler_eq_sum_eval_zero euler_eq_bernoulli euler_eval_zero
  euler_eval_zero_of_even)

/-- **Values of the Bernoulli polynomials at `1/4`** (DLMF 24.4.31):
`Bₙ(1/4) = -((2ⁿ - 2) Bₙ + n 𝐄_{n-1})/4ⁿ`, with the signed Euler numbers `𝐄`. At `n = 0` the term
`n 𝐄_{n-1}` is `0` and both sides are `1`. -/
theorem bernoulli_eval_inv_four (n : ℕ) :
    (Polynomial.bernoulli n).eval 4⁻¹ =
      -((2 ^ n - 2) * bernoulli n + n * eulerNumber (n - 1)) / 4 ^ n := by
  cases n with
  | zero => norm_num
  | succ n =>
    -- The sum `B(1/4) + B(3/4)`, from the multiplication theorem at `1/4`.
    have hsum : (Polynomial.bernoulli (n + 1)).eval 2⁻¹ = 2 ^ (n + 1) / 2 *
        ((Polynomial.bernoulli (n + 1)).eval 4⁻¹ +
          (Polynomial.bernoulli (n + 1)).eval (3 / 4)) := by
      have h := congrArg (Polynomial.eval (4⁻¹ : ℚ))
        (Polynomial.bernoulli_comp_mul (n + 1) two_ne_zero)
      norm_num [sum_range_succ] at h ⊢
      exact h
    -- The difference `B(3/4) - B(1/4)`, from the Euler polynomial at `1/2`.
    have hdiff : (n + 1) * (euler n).eval 2⁻¹ = 2 ^ (n + 1) *
        ((Polynomial.bernoulli (n + 1)).eval (3 / 4) -
          (Polynomial.bernoulli (n + 1)).eval 4⁻¹) := by
      have h := congrArg (Polynomial.eval (2⁻¹ : ℚ)) (euler_eq_bernoulli n)
      norm_num at h ⊢
      rw [h, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    have h4 : (4 : ℚ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by rw [← mul_pow]; norm_num
    rw [Nat.add_sub_cancel, eulerNumber_eq_two_pow_mul_euler_eval, h4, eq_div_iff (by positivity)]
    push_cast
    linear_combination two_pow_mul_bernoulli_eval_inv_two (n + 1) - 2 ^ (n + 1) * hsum +
      2 ^ n * hdiff

/-- For odd `n`, `Bₙ(1/4) = -n 𝐄_{n-1}/4ⁿ`, with the signed Euler numbers `𝐄`. -/
theorem bernoulli_eval_inv_four_of_odd {n : ℕ} (hn : Odd n) :
    (Polynomial.bernoulli n).eval 4⁻¹ = -(n * eulerNumber (n - 1)) / 4 ^ n := by
  have h : ((2 : ℚ) ^ n - 2) * bernoulli n = 0 := by
    rcases eq_or_ne n 1 with rfl | h1
    · norm_num
    · rw [bernoulli_eq_zero_of_odd hn (by grind), mul_zero]
  rw [bernoulli_eval_inv_four, h, zero_add]

/-- The signed Euler numbers through the values of the Euler polynomials at `0`:
`𝐄ₙ = ∑_{k ≤ n} (n choose k) 2ᵏ Eₖ(0)`. -/
theorem eulerNumber_eq_sum_euler_eval_zero (n : ℕ) :
    (eulerNumber n : ℚ) = ∑ k ∈ range (n + 1), n.choose k * 2 ^ k * (euler k).eval 0 := by
  rw [eulerNumber_eq_two_pow_mul_euler_eval, euler_eq_sum_eval_zero, Polynomial.eval_finsetSum,
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h2 : (2 : ℚ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.1 hk)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow, h2]
  field_simp

/-- **Euler numbers through Bernoulli numbers** (DLMF 24.4.17):
`𝐄_{2n} = 1 - ∑_{k=1}^n (2n choose 2k-1) 2^{2k} (2^{2k} - 1) B_{2k}/(2k)`. -/
theorem eulerNumber_two_mul_eq_sum_bernoulli (n : ℕ) :
    (eulerNumber (2 * n) : ℚ) = 1 - ∑ k ∈ Icc 1 n,
      ((2 * n).choose (2 * k - 1) : ℚ) * 2 ^ (2 * k) * (2 ^ (2 * k) - 1) *
        bernoulli (2 * k) / (2 * k) := by
  -- Only `k = 0` and the odd `k = 2j - 1` contribute.
  rw [eulerNumber_eq_sum_euler_eval_zero, sum_range_succ', add_comm, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  · simp
  symm
  refine sum_of_injOn (fun k ↦ 2 * k - 2) ?_ ?_ ?_ ?_
  · intro a ha b hb h
    simp only [coe_Icc, Set.mem_Icc] at ha hb h
    omega
  · intro a ha
    simp only [coe_Icc, Set.mem_Icc, coe_range, Set.mem_Iio] at ha ⊢
    omega
  · intro i hi hi'
    have hodd : Odd i := Nat.not_even_iff_odd.1 fun ⟨j, hj⟩ ↦
      hi' ⟨j + 1, mem_coe.2 (mem_Icc.2 (by grind)), by grind⟩
    rw [euler_eval_zero_of_even hodd.add_one (by omega), mul_zero]
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hk).1
    rw [show 2 * (j + 1) - 2 + 1 = 2 * j + 1 by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      euler_eval_zero, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      show ((2 * j + 1 : ℕ) : ℚ) + 1 = 2 * ((j + 1 : ℕ) : ℚ) by push_cast; ring]
    ring

/-- **Bernoulli numbers through Euler numbers** (DLMF 24.4.15): for `n ≠ 0`,
`B_{2n} = 2n/(2^{2n} (2^{2n} - 1)) ∑_{k<n} (2n-1 choose 2k) 𝐄_{2k}`, with the signed Euler
numbers `𝐄`. -/
theorem bernoulli_two_mul_eq_sum_eulerNumber {n : ℕ} (hn : n ≠ 0) :
    bernoulli (2 * n) = 2 * n / (2 ^ (2 * n) * (2 ^ (2 * n) - 1)) *
      ∑ k ∈ range n, ((2 * n - 1).choose (2 * k) : ℚ) * eulerNumber (2 * k) := by
  have hpow : ((2 : ℚ) ^ (2 * n) - 1) ≠ 0 :=
    sub_ne_zero.2 (one_lt_pow₀ one_lt_two (by omega)).ne'
  have hsub : 2 * n - 1 + 1 = 2 * n := by omega
  -- The expansion of `E_{2n-1}` at `1/2`, evaluated at `0`: only the even `k = 2j` contribute.
  have hexp : (euler (2 * n - 1)).eval 0 =
      -(2 / 2 ^ (2 * n)) *
        ∑ k ∈ range n, ((2 * n - 1).choose (2 * k) : ℚ) * eulerNumber (2 * k) := by
    rw [euler_eq_sum_eulerNumber, Polynomial.eval_finsetSum, hsub, mul_sum]
    symm
    refine sum_of_injOn (fun k ↦ 2 * k) ?_ ?_ ?_ ?_
    · exact (mul_right_injective₀ two_ne_zero).injOn
    · intro a ha
      simp only [coe_range, Set.mem_Iio] at ha ⊢
      omega
    · intro i hi hi'
      have hodd : Odd i := Nat.not_even_iff_odd.1 fun ⟨j, hj⟩ ↦
        hi' ⟨j, mem_coe.2 (mem_range.2 (by grind)), by grind⟩
      simp [eulerNumber_of_odd hodd]
    · intro k hk
      rw [mem_range] at hk
      have hodd : Odd (2 * n - 1 - 2 * k) := ⟨n - 1 - k, by omega⟩
      have h2 : (2 : ℚ) ^ (2 * n) = 2 * (2 ^ (2 * k) * 2 ^ (2 * n - 1 - 2 * k)) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, zero_sub, hodd.neg_pow, inv_pow, h2]
      field_simp
  have hzero := euler_eval_zero (2 * n - 1)
  rw [hexp, hsub, show ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * n by exact_mod_cast hsub] at hzero
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp at hzero ⊢
  linear_combination hzero

end TauCeti
