/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Series

import TauCeti.Analysis.SpecialFunctions.Integrals.Periodic.Bernoulli
import TauCeti.NumberTheory.Bernoulli.Values

/-!
# Alzer's complete monotonicity and enveloping bounds for Stirling's series

This file derives Alzer's complete monotonicity and enveloping theorems on `(0, ∞)` from the
periodic Bernoulli remainder representation in
`TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Series`.

On the positive real axis `(0, ∞)`, the periodic Bernoulli factor
`(-1)^{n+1} (B_{2n} - B_{2n}({u}))` is nonnegative everywhere and strictly positive on `(0, 1)`.
Consequently every `(-1)^{n+1}`-scaled real Stirling remainder `(-1)^{n+1} r_n(x)` has strictly
alternating derivatives of all orders, establishing Alzer's complete monotonicity theorem: the
functions `F_m = r_{2m+1}` and `G_m = -r_{2m+2}` are strictly completely monotone on `(0, ∞)`.
Comparing consecutive remainders gives the enveloping derivative comparison
`|r_n^{(k)}(x)| < |T_n^{(k)}(x)|` for all `n ≥ 1` and `k : ℕ`, and specializing to `k = 0`
yields the two-sided enveloping brackets for `log Γ(x)` and `|r_n(x)| < |T_n(x)|`.

At a positive integer `n`, the first upper bracket gives Robbins' upper bound for `n!`
with error factor `exp (1 / (12n))`, as used by Bennett and Siksek.

Digamma and polygamma brackets are in
`TauCeti/Analysis/SpecialFunctions/Gamma/Stirling/Polygamma.lean`, and Stieltjes' complex sector
bounds are in `TauCeti/Analysis/SpecialFunctions/Gamma/Stirling/Sector.lean`.

## Main declarations

* `neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_eq_integral`:
  integral representation of `(-1)^k (-1)^{n+1} r_n^{(k)}(x)` on `(0, ∞)`.
* `TauCeti.neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos`,
  `TauCeti.neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos`,
  `TauCeti.neg_one_pow_mul_iteratedDeriv_neg_realStirlingSeriesRemainder_even_pos`: strict sign
  alternation for all orders `k : ℕ`.
* `TauCeti.isCompletelyMonotoneOnIoi_realStirlingSeriesRemainder_odd`,
  `TauCeti.isCompletelyMonotoneOnIoi_neg_realStirlingSeriesRemainder_even`: Alzer's complete
  monotonicity of `F_m = r_{2m+1}` and `G_m = -r_{2m+2}` on `(0, ∞)`.
* `TauCeti.sum_stirlingTerm_lt_log_Gamma_sub`, `TauCeti.log_Gamma_sub_lt_sum_stirlingTerm`,
  `TauCeti.neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_lt`,
  `TauCeti.abs_iteratedDeriv_realStirlingSeriesRemainder_lt_abs_iteratedDeriv_stirlingTerm`,
  `TauCeti.abs_realStirlingSeriesRemainder_lt_abs_stirlingTerm`,
  `TauCeti.neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos`,
  `TauCeti.neg_one_pow_succ_mul_stirlingTerm_pos`: enveloping inequalities and strict term signs
  on `(0, ∞)`.
* `TauCeti.factorial_lt_sqrt_two_pi_mul_pow_mul_exp`: Robbins's upper Stirling bound
  `n! < √(2 π n) (n / e)^n exp (1 / (12 n))` for `n ≠ 0`.
* `Stirling.log_stirlingSeq_sub_log_sqrt_pi_le` and `Stirling.stirlingSeq_le_sqrt_pi_mul_exp`
  give upper bounds for `log (stirlingSeq n) - log √π` and `stirlingSeq n` for every natural `n`.
* `Stirling.factorial_le_stirling` gives `n! ≤ √(2πn) (n / e) ^ n exp (1 / (12n))` for `n ≠ 0`.

## References

* H. Alzer, *On some inequalities for the gamma and psi functions*, Math. Comp. 66 (1997),
  373–389, Theorem 8.
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly 62 (1955), 26–29.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §4, eq. (8.4.06).
* T. J. Stieltjes, *Sur le développement de `log Γ(a)`*, J. Math. Pures Appl. (4) 5 (1889),
  425–444.
* H. Robbins, *A Remark on Stirling's Formula*, Amer. Math. Monthly 62 (1955), 26–29.
  We prove a non-strict version of the upper bound in (1)–(2).
* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), proof of Proposition 9.1, p. 384.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped ContDiff Nat

namespace TauCeti

/-! ### Alzer's complete monotonicity and enveloping theorem on `(0, ∞)` -/

/-- Integral representation of `(-1)^k (-1)^{n+1} r_n^{(k)}(x)` on `(0, ∞)` for `n ≥ 1` with
a nonnegative periodic Bernoulli integrand. -/
theorem neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_eq_integral
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) * iteratedDeriv k (realStirlingSeriesRemainder n) x =
      (((2 * n + k - 1)! : ℝ) / ((2 * n)! : ℝ)) *
        ∫ u in Ioi (0 : ℝ),
          (-1 : ℝ) ^ (n + 1) * ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
            (u + x) ^ (2 * n + k) := by
  rw [iteratedDeriv_realStirlingSeriesRemainder hn k hx]
  have hint_mul :
      (-1 : ℝ) ^ (n + 1) *
        ∫ u in Ioi (0 : ℝ),
          ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) / (u + x) ^ (2 * n + k) =
      ∫ u in Ioi (0 : ℝ),
        (-1 : ℝ) ^ (n + 1) * ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
          (u + x) ^ (2 * n + k) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [← hint_mul]
  calc
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
        ((-1 : ℝ) ^ k * (((2 * n + k - 1)! : ℝ) / ((2 * n)! : ℝ)) *
          ∫ u in Ioi (0 : ℝ),
            ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
              (u + x) ^ (2 * n + k))
        = (-1 : ℝ) ^ k * (-1 : ℝ) ^ k *
            ((((2 * n + k - 1)! : ℝ) / ((2 * n)! : ℝ)) *
              ((-1 : ℝ) ^ (n + 1) *
                ∫ u in Ioi (0 : ℝ),
                  ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
                    (u + x) ^ (2 * n + k))) := by ring
    _ = _ := by rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]

/-- For every `n ≥ 1`, `k : ℕ`, and `x > 0`, the `(-1)^{n+1}`-scaled real Stirling remainder
`t ↦ (-1)^{n+1} r_n(t)` has strictly alternating `k`-th derivative:
`0 < (-1)^k * ((-1)^{n+1} r_n)^{(k)}(x)`. -/
theorem neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ k *
      iteratedDeriv k (fun t ↦ (-1 : ℝ) ^ (n + 1) * realStirlingSeriesRemainder n t) x := by
  rw [iteratedDeriv_const_mul_field ((-1 : ℝ) ^ (n + 1)) (realStirlingSeriesRemainder n),
    ← mul_assoc,
    neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_eq_integral
      hn k hx]
  exact mul_pos (by positivity)
    (integral_neg_one_pow_succ_mul_bernoulli_sub_bernoulliFun_div_pow_pos
      hn (by omega : 2 ≤ 2 * n + k) hx)

/-- **Alzer's theorem (odd remainders)**: for every `m, k : ℕ` and `x > 0`,
`0 < (-1)^k * r_{2m+1}^{(k)}(x)`. -/
theorem neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos (m k : ℕ) {x : ℝ}
    (hx : 0 < x) :
    0 < (-1 : ℝ) ^ k * iteratedDeriv k (realStirlingSeriesRemainder (2 * m + 1)) x := by
  have h := neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos
    (n := 2 * m + 1) (by omega) k hx
  have hidx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
    rw [hidx, pow_mul, neg_one_sq, one_pow]
  simpa only [hpow, one_mul] using h

/-- **Alzer's theorem (negated even remainders)**: for every `m, k : ℕ` and `x > 0`,
`0 < (-1)^k * (-r_{2m+2})^{(k)}(x)`. -/
theorem neg_one_pow_mul_iteratedDeriv_neg_realStirlingSeriesRemainder_even_pos (m k : ℕ) {x : ℝ}
    (hx : 0 < x) :
    0 < (-1 : ℝ) ^ k * iteratedDeriv k (fun t ↦ -realStirlingSeriesRemainder (2 * m + 2) t) x := by
  have h := neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos
    (n := 2 * m + 2) (by omega) k hx
  have hpow : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
  simpa only [hpow, neg_one_mul] using h

/-- For every `m : ℕ`, the odd-order real Stirling remainder
`F_m = realStirlingSeriesRemainder (2m + 1)` is completely monotone on `(0, ∞)`
(Alzer 1997, Theorem 8). -/
theorem isCompletelyMonotoneOnIoi_realStirlingSeriesRemainder_odd (m : ℕ) :
    IsCompletelyMonotoneOnIoi (realStirlingSeriesRemainder (2 * m + 1)) :=
  ⟨contDiffOn_realStirlingSeriesRemainder (2 * m + 1),
    fun k _ hx ↦ (neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos m k hx).le⟩

/-- For every `m : ℕ`, the negated even-order real Stirling remainder
`G_m = -realStirlingSeriesRemainder (2m + 2)` is completely monotone on `(0, ∞)`
(Alzer 1997, Theorem 8). -/
theorem isCompletelyMonotoneOnIoi_neg_realStirlingSeriesRemainder_even (m : ℕ) :
    IsCompletelyMonotoneOnIoi (fun t ↦ -realStirlingSeriesRemainder (2 * m + 2) t) :=
  ⟨(contDiffOn_realStirlingSeriesRemainder (2 * m + 2)).neg,
    fun k _ hx ↦ (neg_one_pow_mul_iteratedDeriv_neg_realStirlingSeriesRemainder_even_pos m k hx).le⟩

/-- For `n ≥ 1` and `x > 0`, `realStirlingSeriesRemainder n x` has strict sign `(-1)^{n+1}`. -/
theorem neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    0 < (-1 : ℝ) ^ (n + 1) * realStirlingSeriesRemainder n x := by
  simpa only [pow_zero, one_mul, iteratedDeriv_zero] using
    neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos hn 0 hx

/-- For `n ≥ 1` and `x > 0`, `stirlingTerm n x` has strict sign `(-1)^{n+1}`:
`0 < (-1)^(n+1) * stirlingTerm n x`. -/
theorem neg_one_pow_succ_mul_stirlingTerm_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ (n + 1) * stirlingTerm n x := by
  have hden : 0 < (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * x ^ (2 * n - 1) := by
    have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < 2 * n))
    positivity
  have hB : 0 < (-1 : ℝ) ^ (n + 1) * (bernoulli (2 * n) : ℝ) := by
    exact_mod_cast neg_one_pow_mul_bernoulli_two_mul_pos (by omega : n ≠ 0)
  rw [stirlingTerm_def, mul_div_assoc']
  exact div_pos hB hden

/-- Even-length partial sums of Stirling's series strictly underestimate `log Γ(x)` minus the
leading Stirling terms for every `m : ℕ` and `x > 0`. -/
theorem sum_stirlingTerm_lt_log_Gamma_sub (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ i ∈ Finset.Icc 1 (2 * m), stirlingTerm i x <
      Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) := by
  have h := neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos m 0 hx
  simp only [pow_zero, one_mul, iteratedDeriv_zero, realStirlingSeriesRemainder_def,
    Finset.Ico_add_one_right_eq_Icc] at h
  linarith

/-- Odd-length partial sums of Stirling's series strictly overestimate `log Γ(x)` minus the
leading Stirling terms for every `m : ℕ` and `x > 0`. -/
theorem log_Gamma_sub_lt_sum_stirlingTerm (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) <
      ∑ i ∈ Finset.Icc 1 (2 * m + 1), stirlingTerm i x := by
  have h := neg_one_pow_mul_iteratedDeriv_neg_realStirlingSeriesRemainder_even_pos m 0 hx
  have hidx : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  simp only [pow_zero, one_mul, iteratedDeriv_zero, realStirlingSeriesRemainder_def, hidx,
    Finset.Ico_add_one_right_eq_Icc] at h
  linarith

/-- Enveloping derivative comparison on `(0, ∞)`: for every `n ≥ 1`, `k : ℕ`, and `x > 0`,
`(-1)^k (-1)^{n+1} r_n^{(k)}(x) < (-1)^k (-1)^{n+1} T_n^{(k)}(x)`. -/
theorem neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_lt
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) * iteratedDeriv k (realStirlingSeriesRemainder n) x <
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) * iteratedDeriv k (stirlingTerm n) x := by
  have hsucc : realStirlingSeriesRemainder (n + 1) =
      fun t ↦ realStirlingSeriesRemainder n t - stirlingTerm n t :=
    funext (realStirlingSeriesRemainder_succ n)
  have hcd_r : ContDiffAt ℝ k (realStirlingSeriesRemainder n) x :=
    ((contDiffOn_realStirlingSeriesRemainder n).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)
  have hcd_T : ContDiffAt ℝ k (stirlingTerm n) x := by
    have heq : (stirlingTerm n : ℝ → ℝ) = fun t ↦
        ((bernoulli (2 * n) : ℝ) / ((2 * n : ℝ) * (2 * n - 1 : ℝ))) / t ^ (2 * n - 1) := by
      ext t; simp only [stirlingTerm_def, div_eq_mul_inv, mul_inv]; ring
    rw [heq]
    exact contDiffAt_const.div (contDiffAt_id.pow (2 * n - 1)) (pow_ne_zero _ hx.ne')
  have hderiv : iteratedDeriv k (realStirlingSeriesRemainder (n + 1)) x =
      iteratedDeriv k (realStirlingSeriesRemainder n) x - iteratedDeriv k (stirlingTerm n) x := by
    rw [hsucc, iteratedDeriv_fun_sub hcd_r hcd_T]
  have hpos := neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos
    (n := n + 1) (by omega) k hx
  rw [iteratedDeriv_const_mul_field, hderiv, pow_succ (-1 : ℝ) (n + 1)] at hpos
  linarith

/-- Enveloping derivative bound on `(0, ∞)`: for every `n ≥ 1`, `k : ℕ`, and `x > 0`,
`|r_n^{(k)}(x)| < |T_n^{(k)}(x)|`. -/
theorem abs_iteratedDeriv_realStirlingSeriesRemainder_lt_abs_iteratedDeriv_stirlingTerm
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    |iteratedDeriv k (realStirlingSeriesRemainder n) x| <
      |iteratedDeriv k (stirlingTerm n) x| := by
  have h1 : 0 < (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
      iteratedDeriv k (realStirlingSeriesRemainder n) x := by
    simpa only [iteratedDeriv_const_mul_field, mul_assoc] using
      neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos hn k hx
  have h2 := neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_lt
    hn k hx
  have habs_r : |iteratedDeriv k (realStirlingSeriesRemainder n) x| =
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
        iteratedDeriv k (realStirlingSeriesRemainder n) x := by
    simpa [abs_mul] using abs_of_pos h1
  have habs_T : |iteratedDeriv k (stirlingTerm n) x| =
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) * iteratedDeriv k (stirlingTerm n) x := by
    simpa [abs_mul] using abs_of_pos (h1.trans h2)
  rwa [habs_r, habs_T]

/-- Enveloping bound on `(0, ∞)`: for every `n ≥ 1` and `x > 0`, the Stirling remainder is strictly
smaller in absolute value than the first omitted term: `|r_n(x)| < |T_n(x)|`. -/
theorem abs_realStirlingSeriesRemainder_lt_abs_stirlingTerm {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    |realStirlingSeriesRemainder n x| < |stirlingTerm n x| := by
  simpa only [iteratedDeriv_zero] using
    abs_iteratedDeriv_realStirlingSeriesRemainder_lt_abs_iteratedDeriv_stirlingTerm hn 0 hx

/-- **Robbins's upper Stirling bound**: for every `n ≠ 0`,
`n! < √(2 π n) (n / e)^n exp (1 / (12 n))`. This is `log_Gamma_sub_lt_sum_stirlingTerm` at
`m = 0` and `x = n`, combined with `n! = n Γ(n)`. -/
theorem factorial_lt_sqrt_two_pi_mul_pow_mul_exp {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) < √(2 * π * n) * (n / Real.exp 1) ^ n * Real.exp (1 / (12 * n)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h := log_Gamma_sub_lt_sum_stirlingTerm 0 hn0
  simp only [mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, stirlingTerm_one] at h
  have hfac : (n ! : ℝ) = n * Real.Gamma n := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn0.ne']
  have hL : Real.log (n ! : ℝ) = Real.log n + Real.log (Real.Gamma n) := by
    rw [hfac, Real.log_mul hn0.ne' (Real.Gamma_pos_of_pos hn0).ne']
  -- The logarithm of the right side splits into elementary terms.
  have hR : Real.log (√(2 * π * n) * (n / Real.exp 1) ^ n * Real.exp (1 / (12 * n))) =
      Real.log (2 * π * n) / 2 + n * (Real.log n - 1) + 1 / (12 * n) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_sqrt (by positivity)]
  have h2pi : Real.log (2 * π * n) = Real.log (2 * π) + Real.log n :=
    Real.log_mul (by positivity) hn0.ne'
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), hL, hR, h2pi]
  linarith

end TauCeti

namespace Stirling

/-- For every natural `n`, the difference between `log (stirlingSeq n)` and its limit
`log √π` is bounded above by `1 / (12n)`. -/
theorem log_stirlingSeq_sub_log_sqrt_pi_le (n : ℕ) :
    Real.log (stirlingSeq n) - Real.log √π ≤ 1 / (12 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [stirlingSeq_zero, Real.log_zero, Nat.cast_zero, mul_zero, div_zero, sub_nonpos]
      using log_nonneg (one_le_sqrt.mpr (one_le_two.trans two_le_pi))
  have hx : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := TauCeti.log_Gamma_sub_lt_sum_stirlingTerm 0 hx
  simp only [Nat.mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton,
    TauCeti.stirlingTerm_one, Real.log_mul two_ne_zero pi_ne_zero] at h
  -- Writing n! as n Γ(n) identifies the logarithmic error with the remainder at n.
  rw [log_stirlingSeq_formula, ← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Gamma_pos_of_pos hx).ne']
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_exp, log_sqrt]
  linarith only [h]

/-- The Stirling sequence is at most `√π exp (1 / (12n))` for every natural `n`. -/
theorem stirlingSeq_le_sqrt_pi_mul_exp (n : ℕ) :
    stirlingSeq n ≤ √π * Real.exp (1 / (12 * n)) := by
  rw [← Real.exp_log (by positivity : 0 < √π), ← Real.exp_add]
  exact le_exp_of_log_le (sub_le_iff_le_add'.mp (log_stirlingSeq_sub_log_sqrt_pi_le n))

/-- Stirling's upper bound for `n ≠ 0` with error factor `exp (1 / (12n))`, complementing
`Stirling.le_factorial_stirling`. -/
theorem factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ √(2 * π * n) * (n / Real.exp 1) ^ n * Real.exp (1 / (12 * n)) := by
  have h := stirlingSeq_le_sqrt_pi_mul_exp n
  rw [stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [mul_right_comm (2 : ℝ) π, sqrt_mul (by positivity) π]
  ac_rfl

end Stirling
