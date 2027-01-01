/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ArithmeticFunction.EulerProduct
import TauCeti.NumberTheory.Primorial
import TauCeti.NumberTheory.SelbergSieve.DensitySum

/-!
# The Daboussi–Rivat tail bound for smooth squarefree numbers

Let `f` be a real multiplicative arithmetic function with `0 ≤ f p` for the primes `p ≤ z`.
The squarefree numbers in `Nat.smoothNumbers (z + 1)` are exactly the divisors of
`primorial z` (`Nat.mem_divisors_primorial`), so the sum of `f n` over them is
`∏_{p ≤ z} (1 + f p)` (`ArithmeticFunction.IsMultiplicative.sum_divisors_primorial`).
Write `S = ∑_{p ≤ z} f p log p / (1 + f p)` and `K t = log t - 1 + t⁻¹`.
The bounds are special cases of the Rankin tail bound
`TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp`, which also yields
Greaves's bound for Selberg's density sum.

## Main results

* `ArithmeticFunction.IsMultiplicative.sum_divisors_gt_le_div_rpow`: Rankin's bound for the
  divisors of any squarefree natural number.
* `ArithmeticFunction.IsMultiplicative.sum_divisors_primorial_gt_le_of_mul_sum_le`:
  for `1 ≤ t` and `t S ≤ log y`, the tail over `n > y` is at most
  `(∏_{p ≤ z} (1 + f p)) exp (-(log y / log z) K t)`.
* the lower bound `..._of_mul_sum_le` for the sum over `n ≤ y`:
  for `1 ≤ t` and `t S ≤ log y`, the sum over `n ≤ y` is at least
  `(∏_{p ≤ z} (1 + f p)) (1 - exp (-(log y / log z) K t))`.
* `ArithmeticFunction.IsMultiplicative.sum_divisors_primorial_gt_le`: for `S ≤ log y`,
  `∑_{n > y} f n ≤ (∏_{p ≤ z} (1 + f p)) * exp (-(log y / log z) * K (log y / S))`.
* `ArithmeticFunction.IsMultiplicative.prod_mul_one_sub_exp_le_sum_divisors_primorial_le`:
  for `S ≤ log y`,
  `∑_{n ≤ y} f n ≥ (∏_{p ≤ z} (1 + f p)) * (1 - exp (-(log y / log z) * K (log y / S)))`.
* `..._of_seven_mul_le`: both bounds with `K 7` in place of `K t` when `7 S ≤ log y`.

## References

* H. Daboussi, J. Rivat, *Explicit upper bounds for exponential sums over primes*,
  Math. Comp. 70 (2001), 431–447, Lemma 4.
-/

public section

open Finset

namespace ArithmeticFunction.IsMultiplicative

/-- Rankin's trick: for a real multiplicative `f` with `0 ≤ f p` at the prime factors of a
squarefree `N`, `a ≥ 0` and `y > 0`,
`∑_{n ∣ N, n > y} f n ≤ (∏_{p ∣ N} (1 + f p p^a)) / y^a`. -/
theorem sum_divisors_gt_le_div_rpow {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {N : ℕ} (hN : Squarefree N)
    (hf0 : ∀ p ∈ N.primeFactors, 0 ≤ f p) {a y : ℝ}
    (ha : 0 ≤ a) (hy : 0 < y) :
    ∑ n ∈ N.divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ N.primeFactors, (1 + f p * (p : ℝ) ^ a)) / y ^ a := by
  have h := TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow
    (P := N.primeFactors) (w := f) (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) hf0 ha hy
  rw [Nat.prod_primeFactors_of_squarefree hN] at h
  refine le_of_eq_of_le (sum_congr rfl fun n hn ↦ ?_) h
  exact (hf.prod_primeFactors
    (hN.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.1 hn).1))).symm

/-- For a real multiplicative `f`, if the divisors `n > y` of `primorial z` carry at most
`(∏_{p ≤ z} (1 + f p)) E`, then the divisors `n ≤ y` carry at least
`(∏_{p ≤ z} (1 + f p)) (1 - E)`. -/
theorem prod_mul_one_sub_le_sum_divisors_primorial_le {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} {y E : ℝ}
    (h : ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) * E) :
    (∏ p ∈ Nat.primesLE z, (1 + f p)) * (1 - E) ≤
      ∑ n ∈ (primorial z).divisors with ((n : ℕ) : ℝ) ≤ y, f n := by
  have hsplit :=
    sum_filter_add_sum_filter_not (primorial z).divisors (fun n : ℕ ↦ (n : ℝ) ≤ y) f
  simp only [not_le] at hsplit
  rw [hf.sum_divisors_primorial z] at hsplit
  rw [mul_sub, mul_one]
  linarith

/-- **Daboussi–Rivat tail bound with a free parameter.** For a real multiplicative `f` with
`0 ≤ f p` at the primes `p ≤ z`, `1 ≤ t` and `t S ≤ log y`, where
`S = ∑_{p ≤ z} f p log p / (1 + f p)`, the sum of `f` over the squarefree `(z + 1)`-smooth
`n > y` is at most `(∏_{p ≤ z} (1 + f p)) exp (-(log y / log z) K t)`,
`K t = log t - 1 + t⁻¹`. -/
theorem sum_divisors_primorial_gt_le_of_mul_sum_le {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y t : ℝ}
    (ht : 1 ≤ t) (hy : 0 < y)
    (hty : t * ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        Real.exp (-(Real.log y / Real.log z) * (Real.log t - 1 + t⁻¹)) := by
  have h := TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp
    (P := Nat.primesLE z) (w := f) (z := (z : ℝ))
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) hf0
    (fun _ hp ↦ by exact_mod_cast (Nat.mem_primesLE.1 hp).1) ht hy hty
  refine le_of_eq_of_le ?_ h
  conv_rhs => rw [← primorial_eq_prod_primesLE]
  refine sum_congr rfl fun n hn ↦ ?_
  exact (hf.prod_primeFactors (Nat.mem_divisors_primorial.1 (mem_filter.1 hn).1).1).symm

/-- For a real multiplicative `f` with `0 ≤ f p` at the primes `p ≤ z`, `1 ≤ t` and
`t S ≤ log y`, where `S = ∑_{p ≤ z} f p log p / (1 + f p)`, the sum of `f` over the squarefree
`(z + 1)`-smooth `n ≤ y` is at least
`(∏_{p ≤ z} (1 + f p)) (1 - exp (-(log y / log z) K t))`, `K t = log t - 1 + t⁻¹`. -/
theorem prod_mul_one_sub_exp_le_sum_divisors_primorial_le_of_mul_sum_le
    {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) {z : ℕ}
    (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y t : ℝ} (ht : 1 ≤ t) (hy : 0 < y)
    (hty : t * ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        (1 - Real.exp (-(Real.log y / Real.log z) * (Real.log t - 1 + t⁻¹))) ≤
      ∑ n ∈ (primorial z).divisors with ((n : ℕ) : ℝ) ≤ y, f n :=
  hf.prod_mul_one_sub_le_sum_divisors_primorial_le
    (hf.sum_divisors_primorial_gt_le_of_mul_sum_le hf0 ht hy hty)


/-- **Daboussi–Rivat tail bound.** For a real multiplicative `f` with `0 ≤ f p` at the primes
`p ≤ z`, with `S = ∑_{p ≤ z} f p log p / (1 + f p)` and `S ≤ log y`, the sum of `f` over the
squarefree `(z + 1)`-smooth `n > y` is at most
`(∏_{p ≤ z} (1 + f p)) exp (-(log y / log z) K (log y / S))`, `K t = log t - 1 + t⁻¹`. -/
theorem sum_divisors_primorial_gt_le {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ} (hy : 0 < y)
    (hSy : ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        Real.exp (-(Real.log y / Real.log z) *
          (Real.log (Real.log y / ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p))
            - 1 + (Real.log y / ∑ p ∈ Nat.primesLE z,
              f p * Real.log p / (1 + f p))⁻¹)) := by
  set S := ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p)
  have hS0 : 0 ≤ S :=
    sum_nonneg fun p hp ↦ div_nonneg (mul_nonneg (hf0 p hp) (Real.log_natCast_nonneg p))
      (by linarith [hf0 p hp])
  have hP : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 + f p) :=
    prod_nonneg fun p hp ↦ by linarith [hf0 p hp]
  rcases hS0.eq_or_lt with hS | hS
  · -- For `S = 0`, the bound at `t = 1` is stronger than the stated bound.
    have h := hf.sum_divisors_primorial_gt_le_of_mul_sum_le (t := 1) hf0 le_rfl hy
      (by simpa using hSy)
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP)
    rw [← hS]
    simp only [Real.log_one, inv_one, div_zero, Real.log_zero, inv_zero]
    have : 0 ≤ Real.log y / Real.log z :=
      div_nonneg (by linarith) (Real.log_natCast_nonneg z)
    linarith
  · exact hf.sum_divisors_primorial_gt_le_of_mul_sum_le hf0 ((one_le_div hS).2 hSy) hy
      (by rw [div_mul_cancel₀ _ hS.ne'])

/-- For a real multiplicative `f` with `0 ≤ f p` at the primes `p ≤ z`, with
`S = ∑_{p ≤ z} f p log p / (1 + f p)` and `S ≤ log y`,
`∑_{n ≤ y} f n ≥ (∏_{p ≤ z} (1 + f p)) * (1 - exp (-(log y / log z) * K (log y / S)))`,
where the sum runs over the squarefree `(z + 1)`-smooth numbers and `K t = log t - 1 + t⁻¹`. -/
theorem prod_mul_one_sub_exp_le_sum_divisors_primorial_le {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ}
    (hy : 0 < y)
    (hSy : ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        (1 - Real.exp (-(Real.log y / Real.log z) *
          (Real.log (Real.log y / ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p))
            - 1 + (Real.log y / ∑ p ∈ Nat.primesLE z,
              f p * Real.log p / (1 + f p))⁻¹))) ≤
      ∑ n ∈ (primorial z).divisors with ((n : ℕ) : ℝ) ≤ y, f n := by
  set S := ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p)
  have hS0 : 0 ≤ S :=
    sum_nonneg fun p hp ↦ div_nonneg (mul_nonneg (hf0 p hp) (Real.log_natCast_nonneg p))
      (by linarith [hf0 p hp])
  have hP : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 + f p) :=
    prod_nonneg fun p hp ↦ by linarith [hf0 p hp]
  rcases hS0.eq_or_lt with hS | hS
  · have h := hf.prod_mul_one_sub_exp_le_sum_divisors_primorial_le_of_mul_sum_le
      (t := 1) hf0 le_rfl hy (by simpa using hSy)
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.2 ?_) 1) hP).trans h
    rw [← hS]
    simp only [Real.log_one, inv_one, div_zero, Real.log_zero, inv_zero]
    have : 0 ≤ Real.log y / Real.log z :=
      div_nonneg (by linarith) (Real.log_natCast_nonneg z)
    linarith
  · exact hf.prod_mul_one_sub_exp_le_sum_divisors_primorial_le_of_mul_sum_le hf0
      ((one_le_div hS).2 hSy) hy (by rw [div_mul_cancel₀ _ hS.ne'])

/-- For a real multiplicative `f` with `0 ≤ f p` at the primes `p ≤ z` and `7 S ≤ log y`, where
`S = ∑_{p ≤ z} f p log p / (1 + f p)`, the sum of `f` over the squarefree `(z + 1)`-smooth
`n > y` is at most `(∏_{p ≤ z} (1 + f p)) exp (-(log y / log z) K 7)`,
`K 7 = log 7 - 1 + 7⁻¹`. -/
theorem sum_divisors_primorial_gt_le_of_seven_mul_le {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {z : ℕ} (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ}
    (hy : 0 < y)
    (hSy : 7 * ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    ∑ n ∈ (primorial z).divisors with y < ((n : ℕ) : ℝ), f n ≤
      (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        Real.exp (-(Real.log y / Real.log z) * (Real.log 7 - 1 + 7⁻¹)) :=
  hf.sum_divisors_primorial_gt_le_of_mul_sum_le hf0 (by norm_num) hy hSy

/-- For a real multiplicative `f` with `0 ≤ f p` at the primes `p ≤ z` and `7 S ≤ log y`, where
`S = ∑_{p ≤ z} f p log p / (1 + f p)`, the sum of `f` over the squarefree `(z + 1)`-smooth
`n ≤ y` is at least `(∏_{p ≤ z} (1 + f p)) (1 - exp (-(log y / log z) K 7))`,
`K 7 = log 7 - 1 + 7⁻¹`. -/
theorem prod_mul_one_sub_exp_le_sum_divisors_primorial_le_of_seven_mul_le
    {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) {z : ℕ}
    (hf0 : ∀ p ∈ Nat.primesLE z, 0 ≤ f p) {y : ℝ} (hy : 0 < y)
    (hSy : 7 * ∑ p ∈ Nat.primesLE z, f p * Real.log p / (1 + f p) ≤ Real.log y) :
    (∏ p ∈ Nat.primesLE z, (1 + f p)) *
        (1 - Real.exp (-(Real.log y / Real.log z) * (Real.log 7 - 1 + 7⁻¹))) ≤
      ∑ n ∈ (primorial z).divisors with ((n : ℕ) : ℝ) ≤ y, f n :=
  hf.prod_mul_one_sub_exp_le_sum_divisors_primorial_le_of_mul_sum_le hf0 (by norm_num) hy hSy

end ArithmeticFunction.IsMultiplicative
