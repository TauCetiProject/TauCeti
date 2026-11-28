/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.Chebyshev.Basic

/-!
# Explicit bounds for the difference `ψ − θ` and `ψ ↔ θ` transfers

For real `x ≥ 0`, Mathlib's `Chebyshev.psi_eq_sum_theta` writes `ψ(x) = ∑_{k ≥ 1} θ(x^{1/k})`, the
terms with `k > log x / log 2` vanishing. Splitting off `k = 1` and `k = 2`,

`ψ(x) − θ(x) = θ(√x) + ∑_{3 ≤ k ≤ log x / log 2} θ(x^{1/k})`,

and this file turns that decomposition into the explicit two-sided bounds for `ψ − θ` used to pass
between bounds for `ψ` and for `θ`:

* from any bound `θ(y) ≤ c y` on `y ≥ 2`,
  `ψ(x) − θ(x) ≤ c (√x + (log x / log 2 − 2)⁺ x^{1/3})`; at `c = log 4`
  (`Chebyshev.theta_le_log4_mul_x`) this is unconditional;
* from `a y ≤ θ(y)` for `y ≥ y₀`, the lower bound `a √x + θ(x^{1/3}) ≤ ψ(x) − θ(x)` for
  `x ≥ y₀²`; and from `θ(y) ≤ c' y` for `y ≥ y₀` together with the preceding global bound
  `θ(y) ≤ c y` for `y ≥ 2`, the two-coefficient upper bound
  `ψ(x) − θ(x) ≤ c' √x + c (log x / log 2 − 2) x^{1/3}` for `x ≥ 4` and `x ≥ y₀²` (which improves
  the preceding bound when `c' < c`);
* controlling the cube-root tail by the dimensionless coefficient
  `Chebyshev.psiSubThetaTailCoeff x = ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ (1 / k - 1 / 3)`, which
  vanishes for `0 ≤ x < 8`, is strictly decreasing on `[2 ^ n, 2 ^ (n + 1))` for `n ≥ 4`,
  satisfies `f (2 ^ (n + 1)) < f (2 ^ n)` for `n ≥ 9`, and is bounded uniformly for `x ≥ X ≥ 2 ^ 8`
  by the antitone envelope
  `Chebyshev.psiSubThetaTailBound X = max (f X) (f (2 ^ (⌊log X / log 2⌋₊ + 1)))`, yielding
  Propositions 3–4, Corollary 3.1, and Theorem 5 of Broadbent, Kadiri, Lumley, Ng, and Wilk
  (2021);
* conversely, a bound for `ψ` gives one for `θ` through Costa Pereira's comparison
  `ψ(x) − θ(x) ≤ ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})` (Lemma 11 of Broadbent et al.).

## Main definitions

* `Chebyshev.psiSubThetaTailCoeff`: the cube-root tail coefficient
  `∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ (1 / k - 1 / 3)`.
* `Chebyshev.psiSubThetaTailBound`: the uniform dyadic envelope
  `max (psiSubThetaTailCoeff X) (psiSubThetaTailCoeff (2 ^ (⌊log X / log 2⌋₊ + 1)))`.
* `Chebyshev.psiSubThetaSqrtCoeff`: the square-root coefficient in Theorem 5 of Broadbent et al.,
  `1 + ε (log x₁)` for `b ≤ 2 * log x₁` and `1 + ε (b / 2)` otherwise.
* `Chebyshev.psiSubThetaCbrtCoeff`: the cube-root coefficient
  `(1 + ε (log x₁)) * psiSubThetaTailBound (exp b)` in Theorem 5 of Broadbent et al.

## Main results

* `Chebyshev.psi_eq_theta_add_theta_sqrt_add_sum`, `Chebyshev.psi_sub_theta_eq_theta_sqrt_add_sum`,
  `Chebyshev.psi_sub_theta_eq_sum_theta`: the exact decompositions of `ψ(x)` and `ψ(x) − θ(x)`.
* `Chebyshev.theta_sqrt_add_theta_rpow_le_psi_sub_theta`, `Chebyshev.theta_sqrt_le_psi_sub_theta`:
  unconditional lower bounds on `ψ(x) − θ(x)`.
* `Chebyshev.psi_sub_theta_sub_theta_sqrt_le_mul_theta_rpow`: pointwise cube-root upper bound on
  `ψ(x) − θ(x) − θ(√x)`.
* `Chebyshev.psi_sub_theta_le_mul_sqrt_add_mul_max_mul_rpow`,
  `Chebyshev.psi_sub_theta_le_of_theta_le`, `Chebyshev.psi_sub_theta_le_log_four_mul`,
  `Chebyshev.psi_sub_theta_le_mul_sqrt_add_mul_sub_mul_rpow`,
  `Chebyshev.mul_sqrt_add_theta_rpow_le_psi_sub_theta`,
  `Chebyshev.psi_sub_theta_le_mul_add_mul_of_theta_le`: unconditional and general-`θ` bounds on
  `ψ − θ`.
* `Chebyshev.psi_sub_mul_le_theta`: lower bound for `θ` from a linear upper bound for `ψ`.
* `Chebyshev.abs_theta_sub_self_le_of_theta_le`, `Chebyshev.abs_psi_sub_self_le_of_theta_le`,
  `Chebyshev.abs_theta_sub_self_le_mul_of_theta_le_of_abs_psi_sub_self_le`,
  `Chebyshev.abs_theta_sub_self_le_mul_of_abs_psi_sub_self_le`,
  `Chebyshev.abs_psi_sub_self_le_mul_of_theta_le_of_abs_theta_sub_self_le`,
  `Chebyshev.abs_psi_sub_self_le_mul_of_abs_theta_sub_self_le`: additive and relative-error
  conversions between bounds for `|ψ(x) − x|` and `|θ(x) − x|`.
* `Chebyshev.psiSubThetaTailCoeff_eq_zero_iff`,
  `Chebyshev.psiSubThetaTailCoeff_mul_rpow`,
  `Chebyshev.psiSubThetaTailCoeff_eq_sum_of_mem_Ico`,
  `Chebyshev.sum_theta_rpow_le_mul_psiSubThetaTailCoeff_mul_rpow`,
  `Chebyshev.strictAntiOn_psiSubThetaTailCoeff_Ico_two_pow`,
  `Chebyshev.psiSubThetaTailCoeff_two_pow_succ_lt`,
  `Chebyshev.psiSubThetaTailCoeff_two_pow_eight_lt_two_pow_nine`,
  `Chebyshev.psiSubThetaTailCoeff_le_psiSubThetaTailBound`,
  `Chebyshev.psiSubThetaTailBound_le_iff_forall`,
  `Chebyshev.antitoneOn_psiSubThetaTailBound`: vanishing, dyadic monotonicity, sharpness, and
  uniform least-upper-bound envelope for `psiSubThetaTailCoeff`.
* `Chebyshev.psi_sub_theta_sub_theta_sqrt_le`,
  `Chebyshev.psi_sub_theta_le_mul_sqrt_add_mul_psiSubThetaTailBound_mul_rpow`,
  `Chebyshev.theta_le_of_theta_le_self_of_psi_le`,
  `Chebyshev.psiSubThetaSqrtCoeff_of_le`, `Chebyshev.psiSubThetaSqrtCoeff_of_lt`,
  `Chebyshev.psiSubThetaSqrtCoeff_eq_one_add_error_max`,
  `Chebyshev.psi_sub_theta_le_of_exp_le_of_psi_le_mul`,
  `Chebyshev.psi_sub_theta_le_mul_rpow_sum_mul`,
  `Chebyshev.mul_le_theta_of_exp_le_of_le_psi`: general-input transfer bounds of Broadbent, Kadiri,
  Lumley, Ng, and Wilk.
* `Chebyshev.psi_sub_psi_eq_sum_Ioc`, `Chebyshev.theta_sub_theta_eq_sum_Ioc`: for `y ≤ x`, the
  differences `ψ(x) − ψ(y)` and `θ(x) − θ(y)` as sums over the integers and primes of `(y, x]`.
* `Chebyshev.norm_sum_Ioc_vonMangoldt_smul_sub_le`: for coefficients of norm at most `1`,
  replacing `Λ` by `log` at the primes of `(y, x]` changes a weighted sum by at most the
  prime-power mass `(ψ(x) − θ(x)) − (ψ(y) − θ(y))`.
* `Chebyshev.psi_sub_theta_lt_mul_of_two_mul_ten_pow_le`,
  `Chebyshev.psi_sub_theta_sub_psi_sub_theta_half_lt`: for `k ≥ 2 · 10^10`,
  `ψ(k) − θ(k) < (367 / 8000000) k`, and the same bound for the prime-power mass of `(k / 2, k]`.
* `Chebyshev.lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime`: for `k ≥ 2 · 10^10`, a
  lower bound `(1 − 3 · 0.002811) k / 8` for a sum of `(log p) b(p)` over the primes of
  `(k / 2, k]` gives the lower bound `0.1239 k` for the sum of `Λ(n) b(n)`, when `‖b‖ ≤ 1` on
  `(k / 2, k]`.

## References

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), 64–94.
* L. Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*, Math. Comp. 30
  (1976), 337–360, which displays the same decomposition of `ψ − θ`.
* N. Costa Pereira, *Estimates for the Chebyshev function `ψ(x) - θ(x)`*,
  Math. Comp. 44 (1985), 211–221.
* S. Broadbent, H. Kadiri, A. Lumley, N. Ng, K. Wilk, *Sharper bounds for the Chebyshev function
  θ(x)*, Math. Comp. 90 (2021), 2281–2315: (2.4), Propositions 3–4, Corollary 3.1, Theorem 5,
  and Lemma 11.
-/

public section

open Finset Real
open scoped Chebyshev

namespace Chebyshev

/-! ### The decomposition of `ψ − θ` -/

/-- For `x ≥ 0` and every `N : ℕ` with `⌊log x / log 2⌋₊ ≤ N`,
`ψ(x) = θ(x) + θ(√x) + ∑_{3 ≤ k ≤ N} θ(x^{1/k})`. -/
theorem psi_eq_theta_add_theta_sqrt_add_sum' {x : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hN : ⌊log x / log 2⌋₊ ≤ N) :
    ψ x = θ x + θ √x + ∑ k ∈ Icc 3 N, θ (x ^ ((1 : ℝ) / k)) := by
  have hIcc : Icc 3 (max N 2) = Icc 3 N := by
    rcases le_total N 2 with h | h
    · rw [max_eq_right h, Icc_eq_empty (by omega), Icc_eq_empty (by omega)]
    · rw [max_eq_left h]
  have hsplit : Icc 1 (max N 2) = insert 1 (insert 2 (Icc 3 (max N 2))) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [psi_eq_sum_theta' hx (hN.trans (le_max_left N 2)), hsplit, sum_insert (by simp),
    sum_insert (by simp), hIcc]
  simp [sqrt_eq_rpow, add_assoc]

/-- For `x ≥ 0`, `ψ(x) = θ(x) + θ(√x) + ∑_{3 ≤ k ≤ log x / log 2} θ(x^{1/k})`. -/
theorem psi_eq_theta_add_theta_sqrt_add_sum {x : ℝ} (hx : 0 ≤ x) :
    ψ x = θ x + θ √x + ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / k)) :=
  psi_eq_theta_add_theta_sqrt_add_sum' hx le_rfl

/-- For `x ≥ 0` and every `N : ℕ` with `⌊log x / log 2⌋₊ ≤ N`,
`ψ(x) − θ(x) = θ(√x) + ∑_{3 ≤ k ≤ N} θ(x^{1/k})`. -/
theorem psi_sub_theta_eq_theta_sqrt_add_sum' {x : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hN : ⌊log x / log 2⌋₊ ≤ N) :
    ψ x - θ x = θ √x + ∑ k ∈ Icc 3 N, θ (x ^ ((1 : ℝ) / k)) := by
  rw [psi_eq_theta_add_theta_sqrt_add_sum' hx hN, add_assoc, add_sub_cancel_left]

/-- For `x ≥ 0`, `ψ(x) − θ(x) = θ(√x) + ∑_{3 ≤ k ≤ log x / log 2} θ(x^{1/k})`. -/
theorem psi_sub_theta_eq_theta_sqrt_add_sum {x : ℝ} (hx : 0 ≤ x) :
    ψ x - θ x = θ √x + ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / k)) :=
  psi_sub_theta_eq_theta_sqrt_add_sum' hx le_rfl

/-- For every `x ≥ 0`, `ψ x - θ x = ∑ k ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ (1 / k))`. -/
theorem psi_sub_theta_eq_sum_theta {x : ℝ} (hx : 0 ≤ x) :
    ψ x - θ x = ∑ k ∈ Icc 2 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / k)) := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [psi_eq_zero_of_lt_two hx2, theta_eq_zero_of_lt_two hx2, sub_zero]
    have hlt : ⌊log x / log 2⌋₊ < 1 := by
      rw [← Real.logb, Real.natFloor_logb_lt_iff_lt_pow one_lt_two hx one_ne_zero, pow_one]
      exact hx2
    rw [Icc_eq_empty (by omega), sum_empty]
  · rw [psi_eq_theta_add_sum_theta hx2, add_sub_cancel_left]

/-- The square-root and cube-root terms of the decomposition bound `ψ − θ` from below:
`θ(√x) + θ(x^{1/3}) ≤ ψ(x) − θ(x)` for `x ≥ 0`. -/
theorem theta_sqrt_add_theta_rpow_le_psi_sub_theta {x : ℝ} (hx : 0 ≤ x) :
    θ √x + θ (x ^ ((1 : ℝ) / 3)) ≤ ψ x - θ x := by
  rw [psi_sub_theta_eq_theta_sqrt_add_sum' hx (le_max_left _ 3)]
  have h3 := single_le_sum (f := fun k : ℕ ↦ θ (x ^ ((1 : ℝ) / k))) (fun _ _ ↦ theta_nonneg _)
    (mem_Icc.mpr ⟨le_rfl, le_max_right ⌊log x / log 2⌋₊ 3⟩)
  simp only [Nat.cast_ofNat] at h3
  linarith

/-- Unconditional square-root lower bound: `θ √x ≤ ψ x - θ x` for every real `x`. -/
theorem theta_sqrt_le_psi_sub_theta (x : ℝ) : θ √x ≤ ψ x - θ x := by
  rcases le_or_gt 0 x with hx | hx
  · exact (le_add_of_nonneg_right (theta_nonneg _)).trans
      (theta_sqrt_add_theta_rpow_le_psi_sub_theta hx)
  · simp only [Real.sqrt_eq_zero_of_nonpos hx.le, theta_eq_zero_of_lt_two (x := 0) (by norm_num),
      theta_eq_zero_of_lt_two (x := x) (by linarith), psi_eq_zero_of_lt_two (by linarith),
      sub_zero, le_refl]

/-- Unconditional pointwise cube-root tail bound: for every `x ≥ 0`,
`ψ x - θ x - θ √x ≤ ((⌊log x / log 2⌋₊ - 2 : ℕ) : ℝ) * θ (x ^ (1 / 3))`. -/
theorem psi_sub_theta_sub_theta_sqrt_le_mul_theta_rpow {x : ℝ} (hx : 0 ≤ x) :
    ψ x - θ x - θ √x ≤ ((⌊log x / log 2⌋₊ - 2 : ℕ) : ℝ) * θ (x ^ ((1 : ℝ) / 3)) := by
  rcases lt_or_ge x 8 with hx8 | hx8
  · have hlt : ⌊log x / log 2⌋₊ < 3 := by
      rw [← Real.logb, Real.natFloor_logb_lt_iff_lt_pow one_lt_two hx (by norm_num)]
      linarith
    rw [psi_sub_theta_eq_theta_sqrt_add_sum hx, add_sub_cancel_left, Icc_eq_empty (by omega),
      sum_empty, Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
  · rw [psi_sub_theta_eq_theta_sqrt_add_sum hx, add_sub_cancel_left]
    refine (sum_le_card_nsmul _ _ (θ (x ^ ((1 : ℝ) / 3))) fun k hk ↦ ?_).trans_eq ?_
    · exact theta_mono (rpow_le_rpow_of_exponent_le (by linarith)
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_Icc.mp hk).1)))
    · rw [nsmul_eq_mul, Nat.card_Icc]
      congr 2

/-- The terms with `k ≥ 3` of the decomposition: if `θ(y) ≤ c y` for every `y ≥ 2`, then
`∑_{3 ≤ k ≤ N} θ(x^{1/k}) ≤ c ∑_{3 ≤ k ≤ N} x^{1/k}` for `x ≥ 0`. -/
theorem sum_theta_rpow_le_mul_sum_rpow {c x : ℝ} (hc : ∀ y, 2 ≤ y → θ y ≤ c * y) (hx : 0 ≤ x)
    (N : ℕ) :
    ∑ k ∈ Icc 3 N, θ (x ^ ((1 : ℝ) / k)) ≤ c * ∑ k ∈ Icc 3 N, x ^ ((1 : ℝ) / k) := by
  rw [mul_sum]
  exact sum_le_sum fun k _ ↦ theta_le_mul_of_nonneg (rpow_nonneg hx _) hc

private lemma sum_rpow_one_div_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ ((1 : ℝ) / k) ≤
      max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3) := by
  rw [← Real.logb]
  refine (Real.sum_Icc_floor_logb_rpow_one_div_le one_lt_two hx (by norm_num)).trans_eq ?_
  congr 2
  push_cast
  ring

/-! ### Upper and lower bounds for `ψ − θ` and `ψ ↔ θ` conversions -/

/-- Upper transfer from a global `θ`-bound `θ y ≤ c * y` on `[2, ∞)` and a bound
`θ y ≤ c' * y` on `[y₀, ∞)`: for `y₀ ^ 2 ≤ x`,
`ψ x - θ x ≤ c' * √x + c * max (log x / log 2 - 2) 0 * x ^ (1 / 3)`. -/
theorem psi_sub_theta_le_mul_sqrt_add_mul_max_mul_rpow {c c' y₀ x : ℝ} (hyx : y₀ ^ 2 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) (hθ' : ∀ y, y₀ ≤ y → θ y ≤ c' * y) :
    ψ x - θ x ≤ c' * √x + c * max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3) := by
  have hx : 0 ≤ x := le_trans (sq_nonneg y₀) hyx
  have hc : 0 < c := pos_of_theta_le hθ
  have h1 : θ √x ≤ c' * √x := hθ' √x (Real.le_sqrt_of_sq_le hyx)
  have h2 := (sum_theta_rpow_le_mul_sum_rpow hθ hx ⌊log x / log 2⌋₊).trans
    (mul_le_mul_of_nonneg_left (sum_rpow_one_div_le hx) hc.le)
  rw [psi_sub_theta_eq_theta_sqrt_add_sum hx]
  linarith

/-- General upper bound for `ψ - θ`: if `θ y ≤ c * y` for all `y ≥ 2`, then for every `x ≥ 0`,
`ψ x - θ x ≤ c * (√x + max (log x / log 2 - 2) 0 * x ^ (1 / 3))`. -/
theorem psi_sub_theta_le_of_theta_le {c x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    ψ x - θ x ≤ c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) :=
  (psi_sub_theta_le_mul_sqrt_add_mul_max_mul_rpow (y₀ := 0) (by simpa using hx) hθ
    fun _ hy ↦ theta_le_mul_of_nonneg hy hθ).trans_eq (by ring)

/-- The unconditional bound
`0 ≤ ψ(x) − θ(x) ≤ (log 4) (√x + (log x / log 2 − 2)⁺ x^{1/3})` for `x ≥ 0`; the lower bound is
`Chebyshev.theta_le_psi`. -/
theorem psi_sub_theta_le_log_four_mul {x : ℝ} (hx : 0 ≤ x) :
    ψ x - θ x ≤ log 4 * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) :=
  psi_sub_theta_le_of_theta_le hx fun _ hy ↦ theta_le_log4_mul_x (by linarith)

/-- Upper transfer from `θ`-bounds for `x ≥ max 4 (y₀ ^ 2)`:
`ψ x - θ x ≤ c' * √x + c * (log x / log 2 - 2) * x ^ (1 / 3)`. -/
theorem psi_sub_theta_le_mul_sqrt_add_mul_sub_mul_rpow {c c' y₀ x : ℝ} (hx : 4 ≤ x)
    (hyx : y₀ ^ 2 ≤ x) (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) (hθ' : ∀ y, y₀ ≤ y → θ y ≤ c' * y) :
    ψ x - θ x ≤ c' * √x + c * (log x / log 2 - 2) * x ^ ((1 : ℝ) / 3) := by
  have h2 : (2 : ℝ) ≤ log x / log 2 := by
    rw [← Real.logb, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_two]
    linarith
  simpa only [max_eq_left (sub_nonneg.mpr h2)] using
    psi_sub_theta_le_mul_sqrt_add_mul_max_mul_rpow hyx hθ hθ'

/-- Lower transfer from a `θ`-bound on `[y₀, ∞)`: if `y₀ ^ 2 ≤ x` and `a * y ≤ θ y` for `y ≥ y₀`,
then `a * √x + θ (x ^ (1 / 3)) ≤ ψ x - θ x`. -/
theorem mul_sqrt_add_theta_rpow_le_psi_sub_theta {a y₀ x : ℝ} (hyx : y₀ ^ 2 ≤ x)
    (hθ : ∀ y, y₀ ≤ y → a * y ≤ θ y) :
    a * √x + θ (x ^ ((1 : ℝ) / 3)) ≤ ψ x - θ x := by
  have hx : 0 ≤ x := (sq_nonneg y₀).trans hyx
  have h1 : a * √x ≤ θ √x := hθ √x (Real.le_sqrt_of_sq_le hyx)
  linarith [theta_sqrt_add_theta_rpow_le_psi_sub_theta hx]

private lemma mul_sqrt_add_max_rpow_eq {c x : ℝ} (hx : 0 ≤ x) :
    c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) =
      c * (x ^ (-(1 : ℝ) / 2) +
        max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3)) * x := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · have h1 : x ^ (-(1 : ℝ) / 2) * x = √x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne']
      norm_num
    have h2 : x ^ (-(2 : ℝ) / 3) * x = x ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add_one hx0.ne']
      norm_num
    rw [← h1, ← h2]
    ring

/-- Relative-error form of `psi_sub_theta_le_of_theta_le`: if `θ y ≤ c * y` for all `y ≥ 2`, then
for every `x ≥ 0`,
`ψ x - θ x ≤ c * (x ^ (-1 / 2) + max (log x / log 2 - 2) 0 * x ^ (-2 / 3)) * x`. -/
theorem psi_sub_theta_le_mul_add_mul_of_theta_le {c x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    ψ x - θ x ≤
      c * (x ^ (-(1 : ℝ) / 2) +
        max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3)) * x :=
  (psi_sub_theta_le_of_theta_le hx hθ).trans_eq (mul_sqrt_add_max_rpow_eq hx)

/-- A linear upper bound for `ψ` gives a lower bound for `θ` through Costa Pereira's comparison
`ψ(x) − θ(x) ≤ ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})`: if `ψ(y) ≤ c₀ y` for every `y ≥ 2`, then
`ψ(x) − c₀ (√x + x^{1/3} + x^{1/5}) ≤ θ(x)` for `x ≥ 0`. -/
theorem psi_sub_mul_le_theta {c₀ x : ℝ} (hc₀ : ∀ y, 2 ≤ y → ψ y ≤ c₀ * y) (hx : 0 ≤ x) :
    ψ x - c₀ * (√x + x ^ ((1 : ℝ) / 3) + x ^ ((1 : ℝ) / 5)) ≤ θ x := by
  have := psi_sub_theta_le_psi_add_psi_add_psi x
  simp only [← one_div] at this
  rw [← sqrt_eq_rpow] at this
  have h2 := psi_le_mul_of_nonneg (sqrt_nonneg x) hc₀
  have h3 := psi_le_mul_of_nonneg (rpow_nonneg hx ((1 : ℝ) / 3)) hc₀
  have h5 := psi_le_mul_of_nonneg (rpow_nonneg hx ((1 : ℝ) / 5)) hc₀
  linarith

private lemma abs_psi_sub_theta_le_of_theta_le {c x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    |ψ x - θ x| ≤ c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
  exact psi_sub_theta_le_of_theta_le hx hθ

/-- Additive transfer from `|ψ x - x|` to `|θ x - x|` using a linear bound `θ y ≤ c * y`
on `[2, ∞)`. -/
theorem abs_theta_sub_self_le_of_theta_le {c x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    |θ x - x| ≤
      |ψ x - x| + c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) := by
  calc |θ x - x| ≤ |ψ x - x| + |(θ x - x) - (ψ x - x)| :=
        sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ _)
    _ = |ψ x - x| + |ψ x - θ x| := by rw [sub_sub_sub_cancel_right, abs_sub_comm (θ x) (ψ x)]
    _ ≤ _ := add_le_add le_rfl (abs_psi_sub_theta_le_of_theta_le hx hθ)

/-- Additive transfer from `|θ x - x|` to `|ψ x - x|` using a linear bound `θ y ≤ c * y`
on `[2, ∞)`. -/
theorem abs_psi_sub_self_le_of_theta_le {c x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    |ψ x - x| ≤
      |θ x - x| + c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) := by
  calc |ψ x - x| ≤ |θ x - x| + |(ψ x - x) - (θ x - x)| :=
        sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ _)
    _ = |θ x - x| + |ψ x - θ x| := by rw [sub_sub_sub_cancel_right]
    _ ≤ _ := add_le_add le_rfl (abs_psi_sub_theta_le_of_theta_le hx hθ)

/-- Unconditional additive transfer from `|ψ x - x|` to `|θ x - x|`. -/
theorem abs_theta_sub_self_le_abs_psi_sub_self_add {x : ℝ} (hx : 0 ≤ x) :
    |θ x - x| ≤
      |ψ x - x| + log 4 * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) :=
  abs_theta_sub_self_le_of_theta_le hx fun _ hy ↦ theta_le_log4_mul_x (by linarith)

/-- Unconditional additive transfer from `|θ x - x|` to `|ψ x - x|`. -/
theorem abs_psi_sub_self_le_abs_theta_sub_self_add {x : ℝ} (hx : 0 ≤ x) :
    |ψ x - x| ≤
      |θ x - x| + log 4 * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) :=
  abs_psi_sub_self_le_of_theta_le hx fun _ hy ↦ theta_le_log4_mul_x (by linarith)

private lemma le_mul_of_le_add_mul_sqrt_add_max_rpow {a b c ε x : ℝ} (hx : 0 ≤ x)
    (hab : a ≤ b + c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)))
    (hb : b ≤ ε * x) :
    a ≤ (ε + c * (x ^ (-(1 : ℝ) / 2) +
      max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3))) * x :=
  calc a ≤ b + c * (√x + max (log x / log 2 - 2) 0 * x ^ ((1 : ℝ) / 3)) := hab
    _ = b + c * (x ^ (-(1 : ℝ) / 2) +
          max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3)) * x := by
        rw [mul_sqrt_add_max_rpow_eq hx]
    _ ≤ ε * x + c * (x ^ (-(1 : ℝ) / 2) +
          max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3)) * x :=
        add_le_add hb le_rfl
    _ = _ := by ring

/-- Relative-error transfer from `|ψ x - x| ≤ ε * x` to `|θ x - x|` using `θ y ≤ c * y`
on `[2, ∞)`. -/
theorem abs_theta_sub_self_le_mul_of_theta_le_of_abs_psi_sub_self_le {c ε x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) (hψ : |ψ x - x| ≤ ε * x) :
    |θ x - x| ≤
      (ε + c * (x ^ (-(1 : ℝ) / 2) +
        max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3))) * x :=
  le_mul_of_le_add_mul_sqrt_add_max_rpow hx (abs_theta_sub_self_le_of_theta_le hx hθ) hψ

/-- Unconditional relative-error transfer from `|ψ x - x| ≤ ε * x` to `|θ x - x|`. -/
theorem abs_theta_sub_self_le_mul_of_abs_psi_sub_self_le {ε x : ℝ} (hx : 0 ≤ x)
    (hψ : |ψ x - x| ≤ ε * x) :
    |θ x - x| ≤
      (ε + log 4 * (x ^ (-(1 : ℝ) / 2) +
        max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3))) * x :=
  abs_theta_sub_self_le_mul_of_theta_le_of_abs_psi_sub_self_le hx
    (fun _ hy ↦ theta_le_log4_mul_x (by linarith)) hψ

/-- Relative-error transfer from `|θ x - x| ≤ ε * x` to `|ψ x - x|` using `θ y ≤ c * y`
on `[2, ∞)`. -/
theorem abs_psi_sub_self_le_mul_of_theta_le_of_abs_theta_sub_self_le {c ε x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) (hθx : |θ x - x| ≤ ε * x) :
    |ψ x - x| ≤
      (ε + c * (x ^ (-(1 : ℝ) / 2) +
        max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3))) * x :=
  le_mul_of_le_add_mul_sqrt_add_max_rpow hx (abs_psi_sub_self_le_of_theta_le hx hθ) hθx

/-- Unconditional relative-error transfer from `|θ x - x| ≤ ε * x` to `|ψ x - x|`. -/
theorem abs_psi_sub_self_le_mul_of_abs_theta_sub_self_le {ε x : ℝ} (hx : 0 ≤ x)
    (hθx : |θ x - x| ≤ ε * x) :
    |ψ x - x| ≤
      (ε + log 4 * (x ^ (-(1 : ℝ) / 2) +
        max (log x / log 2 - 2) 0 * x ^ (-(2 : ℝ) / 3))) * x :=
  abs_psi_sub_self_le_mul_of_theta_le_of_abs_theta_sub_self_le hx
    (fun _ hy ↦ theta_le_log4_mul_x (by linarith)) hθx

/-! ### The cube-root tail coefficient and its dyadic envelope -/

/-- The dimensionless coefficient `f(x) = ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ (1 / k - 1 / 3)`
controlling the cube-root tail `∑ k ≥ 3, θ (x ^ (1 / k))` of `ψ x - θ x` (Broadbent, Kadiri,
Lumley, Ng, and Wilk 2021). -/
noncomputable def psiSubThetaTailCoeff (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ ((1 : ℝ) / k - 1 / 3)

/-- Definitional equation for `psiSubThetaTailCoeff`. -/
theorem psiSubThetaTailCoeff_def (x : ℝ) :
    psiSubThetaTailCoeff x = ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ ((1 : ℝ) / k - 1 / 3) := (rfl)

/-- `psiSubThetaTailCoeff x = 0` for `0 ≤ x < 8`. -/
theorem psiSubThetaTailCoeff_eq_zero_of_lt_eight {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x < 8) :
    psiSubThetaTailCoeff x = 0 := by
  rw [psiSubThetaTailCoeff_def]
  have hlt : ⌊log x / log 2⌋₊ < 3 := by
    rw [← Real.logb, Real.natFloor_logb_lt_iff_lt_pow one_lt_two hx0 (by norm_num)]
    linarith
  rw [Icc_eq_empty (by omega), sum_empty]

/-- For `x ≥ 0`, `psiSubThetaTailCoeff x = 0` if and only if `x < 8`. -/
@[simp]
theorem psiSubThetaTailCoeff_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) :
    psiSubThetaTailCoeff x = 0 ↔ x < 8 := by
  refine ⟨fun h0 ↦ ?_, psiSubThetaTailCoeff_eq_zero_of_lt_eight hx⟩
  by_contra! hx8
  have h3 : 3 ≤ ⌊log x / log 2⌋₊ := by
    rw [← Real.logb, Real.le_natFloor_logb_iff_pow_le one_lt_two hx (by norm_num)]
    linarith
  have h1 : (1 : ℝ) ≤ psiSubThetaTailCoeff x := by
    rw [psiSubThetaTailCoeff_def]
    have hmem : (3 : ℕ) ∈ Icc 3 ⌊log x / log 2⌋₊ := mem_Icc.mpr ⟨le_rfl, h3⟩
    simpa using single_le_sum (f := fun k : ℕ ↦ x ^ ((1 : ℝ) / k - 1 / 3))
      (fun _ _ ↦ rpow_nonneg hx _) hmem
  linarith

/-- `psiSubThetaTailCoeff 0 = 0`. -/
@[simp]
theorem psiSubThetaTailCoeff_zero : psiSubThetaTailCoeff 0 = 0 :=
  psiSubThetaTailCoeff_eq_zero_of_lt_eight le_rfl (by norm_num)

/-- `psiSubThetaTailCoeff 1 = 0`. -/
@[simp]
theorem psiSubThetaTailCoeff_one : psiSubThetaTailCoeff 1 = 0 :=
  psiSubThetaTailCoeff_eq_zero_of_lt_eight zero_le_one (by norm_num)

/-- `psiSubThetaTailCoeff x ≥ 0` for every `x ≥ 0`. -/
@[simp]
theorem psiSubThetaTailCoeff_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiSubThetaTailCoeff x := by
  rw [psiSubThetaTailCoeff_def]
  exact sum_nonneg fun _ _ ↦ rpow_nonneg hx _

/-- Multiplying `psiSubThetaTailCoeff x` by `x ^ (1 / 3)` recovers the tail power sum
`∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ (1 / k)` for every `x ≥ 0`. -/
theorem psiSubThetaTailCoeff_mul_rpow {x : ℝ} (hx : 0 ≤ x) :
    psiSubThetaTailCoeff x * x ^ ((1 : ℝ) / 3) =
      ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, x ^ ((1 : ℝ) / k) := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · rw [psiSubThetaTailCoeff_def, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← rpow_add hx0, sub_add_cancel]

/-- Crude upper bound `psiSubThetaTailCoeff x ≤ max (log x / log 2 - 2) 0` for every `x ≥ 0`. -/
theorem psiSubThetaTailCoeff_le_max_sub_two {x : ℝ} (hx : 0 ≤ x) :
    psiSubThetaTailCoeff x ≤ max (log x / log 2 - 2) 0 := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hx0 ((1 : ℝ) / 3))
    exact (psiSubThetaTailCoeff_mul_rpow hx).trans_le (sum_rpow_one_div_le hx)

/-- Exponential evaluation of `psiSubThetaTailCoeff`:
`psiSubThetaTailCoeff (exp b) = ∑ k ∈ Icc 3 ⌊b / log 2⌋₊, exp (b * (1 / k - 1 / 3))`. -/
theorem psiSubThetaTailCoeff_exp (b : ℝ) :
    psiSubThetaTailCoeff (exp b) =
      ∑ k ∈ Icc 3 ⌊b / log 2⌋₊, exp (b * ((1 : ℝ) / k - 1 / 3)) := by
  rw [psiSubThetaTailCoeff_def, log_exp]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← exp_mul]

/-- On the dyadic interval `[2 ^ n, 2 ^ (n + 1))`, `psiSubThetaTailCoeff` has the fixed upper
summation limit `n`. -/
theorem psiSubThetaTailCoeff_eq_sum_of_mem_Ico {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) :
    psiSubThetaTailCoeff x = ∑ k ∈ Icc 3 n, x ^ ((1 : ℝ) / k - 1 / 3) := by
  rw [psiSubThetaTailCoeff_def, ← Real.logb, Real.natFloor_logb_eq_of_mem_Ico one_lt_two hx]

/-- Bound on the cube-root tail `∑ k ≥ 3, θ (x ^ (1 / k))` in terms of `psiSubThetaTailCoeff`:
if `θ y ≤ c * y` for all `y ≥ 2`, then for every `x ≥ 0`,
`∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, θ (x ^ (1 / k)) ≤ c * psiSubThetaTailCoeff x * x ^ (1 / 3)`. -/
theorem sum_theta_rpow_le_mul_psiSubThetaTailCoeff_mul_rpow {c x : ℝ} (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    ∑ k ∈ Icc 3 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / k)) ≤
      c * psiSubThetaTailCoeff x * x ^ ((1 : ℝ) / 3) :=
  (sum_theta_rpow_le_mul_sum_rpow hθ hx _).trans_eq <| by
    rw [mul_assoc, psiSubThetaTailCoeff_mul_rpow hx]

/-- Exact value of `psiSubThetaTailCoeff` at powers of `2`: for `n ≥ 3`,
`psiSubThetaTailCoeff (2 ^ n) = 1 + ∑ k ∈ Icc 4 n, 2 ^ (n / k - n / 3)`. -/
theorem psiSubThetaTailCoeff_two_pow {n : ℕ} (hn : 3 ≤ n) :
    psiSubThetaTailCoeff ((2 : ℝ) ^ n) =
      1 + ∑ k ∈ Icc 4 n, (2 : ℝ) ^ ((n : ℝ) / k - (n : ℝ) / 3) := by
  rw [psiSubThetaTailCoeff_def, ← Real.logb, Real.natFloor_logb_pow_self one_lt_two,
    ← add_sum_Ioc_eq_sum_Icc hn, ← Icc_add_one_left_eq_Ioc]
  congr 1
  · norm_num
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [← rpow_natCast, ← rpow_mul zero_le_two]
    congr 1
    ring

/-- On every dyadic interval `[2 ^ n, 2 ^ (n + 1))`, `psiSubThetaTailCoeff` is antitone. -/
theorem antitoneOn_psiSubThetaTailCoeff_Ico_two_pow (n : ℕ) :
    AntitoneOn psiSubThetaTailCoeff (Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := by
  intro x hx y hy hxy
  rw [psiSubThetaTailCoeff_eq_sum_of_mem_Ico hx, psiSubThetaTailCoeff_eq_sum_of_mem_Ico hy]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  exact sum_le_sum fun k hk ↦
    rpow_le_rpow_of_nonpos hx0 hxy
      (sub_nonpos.mpr
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_Icc.mp hk).1)))

/-- On every dyadic interval `[2 ^ n, 2 ^ (n + 1))` with `n ≥ 4`, `psiSubThetaTailCoeff` is
strictly decreasing. -/
theorem strictAntiOn_psiSubThetaTailCoeff_Ico_two_pow {n : ℕ} (hn : 4 ≤ n) :
    StrictAntiOn psiSubThetaTailCoeff (Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := by
  intro x hx y hy hxy
  rw [psiSubThetaTailCoeff_eq_sum_of_mem_Ico hx, psiSubThetaTailCoeff_eq_sum_of_mem_Ico hy]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  exact sum_lt_sum
    (fun k hk ↦ rpow_le_rpow_of_nonpos hx0 hxy.le
      (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (mem_Icc.mp hk).1))))
    ⟨4, mem_Icc.mpr ⟨by omega, hn⟩, rpow_lt_rpow_of_neg hx0 hxy (by norm_num)⟩

private lemma two_rpow_mul_sub_psiSubThetaTailCoeff_two_pow {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (((n : ℝ) + 1) / 3) *
      (psiSubThetaTailCoeff ((2 : ℝ) ^ n) - psiSubThetaTailCoeff ((2 : ℝ) ^ (n + 1))) =
      (∑ k ∈ Icc 4 n, (2 : ℝ) ^ (((n : ℝ) + 1) / k) *
        ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1)) - 2 := by
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ ((n : ℝ) / k - (n : ℝ) / 3)
  let b : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (((n : ℝ) + 1) / k - ((n : ℝ) + 1) / 3)
  have hsub :
      psiSubThetaTailCoeff ((2 : ℝ) ^ n) - psiSubThetaTailCoeff ((2 : ℝ) ^ (n + 1)) =
        (∑ k ∈ Icc 4 n, (a k - b k)) - (2 : ℝ) ^ (1 - ((n : ℝ) + 1) / 3) := by
    rw [psiSubThetaTailCoeff_two_pow hn, psiSubThetaTailCoeff_two_pow (by omega : 3 ≤ n + 1),
      sum_Icc_succ_top (by omega : 4 ≤ n + 1), Nat.cast_add, Nat.cast_one,
      div_self (by positivity : ((n : ℝ) + 1) ≠ 0)]
    simp only [a, b, sum_sub_distrib]
    ring
  have hterm (k : ℕ) :
      (2 : ℝ) ^ (((n : ℝ) + 1) / 3) * (a k - b k) =
        (2 : ℝ) ^ (((n : ℝ) + 1) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) := by
    have hexp₁ :
        ((n : ℝ) + 1) / 3 + ((n : ℝ) / k - (n : ℝ) / 3) =
          ((n : ℝ) + 1) / k + ((1 : ℝ) / 3 - 1 / k) := by ring
    have hexp₂ :
        ((n : ℝ) + 1) / 3 + (((n : ℝ) + 1) / k - ((n : ℝ) + 1) / 3) =
          ((n : ℝ) + 1) / k := by ring
    simp only [a, b, mul_sub, mul_one, ← rpow_add zero_lt_two, hexp₁, hexp₂]
  rw [hsub, mul_sub, mul_sum, sum_congr rfl fun k _ ↦ hterm k,
    ← rpow_add zero_lt_two, add_sub_cancel, rpow_one]

private lemma Icc_four_nine_eq : Icc (4 : ℕ) 9 = {4, 5, 6, 7, 8, 9} := by decide

private lemma two_lt_sum_Icc_four_nine_term :
    (2 : ℝ) < ∑ k ∈ Icc (4 : ℕ) 9,
      (2 : ℝ) ^ ((10 : ℝ) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) := by
  let L : ℝ := 6931 / 10000
  have hL : L < log 2 := by dsimp only [L]; linarith [log_two_gt_d9]
  have hterm : ∀ k ∈ Icc (4 : ℕ) 9,
      2 * (1 + ((10 : ℝ) / k - 1) * L + (((10 : ℝ) / k - 1) * L) ^ 2 / 2) *
        (((1 : ℝ) / 3 - 1 / k) * L) ≤
      (2 : ℝ) ^ ((10 : ℝ) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) := by
    intro k hk
    have hk4 : (4 : ℝ) ≤ k := Nat.cast_le.mpr (mem_Icc.mp hk).1
    have hk9 : (k : ℝ) ≤ 9 := Nat.cast_le.mpr (mem_Icc.mp hk).2
    have hu1 : 0 ≤ (10 : ℝ) / k - 1 :=
      sub_nonneg.mpr ((one_le_div (by linarith)).mpr (by linarith))
    have hu2 : 0 ≤ (1 : ℝ) / 3 - 1 / k :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have h1 : 2 * (1 + ((10 : ℝ) / k - 1) * L + (((10 : ℝ) / k - 1) * L) ^ 2 / 2) ≤
        (2 : ℝ) ^ ((10 : ℝ) / k) := by
      calc 2 * (1 + ((10 : ℝ) / k - 1) * L + (((10 : ℝ) / k - 1) * L) ^ 2 / 2)
          ≤ 2 * exp (((10 : ℝ) / k - 1) * L) := by
            gcongr; exact quadratic_le_exp_of_nonneg (by positivity)
        _ ≤ 2 * exp (((10 : ℝ) / k - 1) * log 2) := by gcongr
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((10 : ℝ) / k - 1) := by
            rw [rpow_one, rpow_def_of_pos zero_lt_two, mul_comm (log 2)]
        _ = (2 : ℝ) ^ ((10 : ℝ) / k) := by rw [← rpow_add zero_lt_two, add_sub_cancel]
    have h2 : ((1 : ℝ) / 3 - 1 / k) * L ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1 := by
      have hexp := add_one_le_exp (((1 : ℝ) / 3 - 1 / k) * log 2)
      rw [rpow_def_of_pos zero_lt_two, mul_comm (log 2)]
      have hmul : ((1 : ℝ) / 3 - 1 / k) * L ≤ ((1 : ℝ) / 3 - 1 / k) * log 2 := by gcongr
      linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hnum : (2 : ℝ) < ∑ k ∈ Icc (4 : ℕ) 9,
      2 * (1 + ((10 : ℝ) / k - 1) * L + (((10 : ℝ) / k - 1) * L) ^ 2 / 2) *
        (((1 : ℝ) / 3 - 1 / k) * L) := by
    rw [Icc_four_nine_eq]
    norm_num [L]
  exact hnum.trans_le (sum_le_sum hterm)

/-- Strict decrease of `psiSubThetaTailCoeff` at powers of `2` starting at `n = 9`:
`psiSubThetaTailCoeff (2 ^ (n + 1)) < psiSubThetaTailCoeff (2 ^ n)` for every `n ≥ 9`.
The threshold `9` is sharp since `f (2 ^ 8) < f (2 ^ 9)`. -/
theorem psiSubThetaTailCoeff_two_pow_succ_lt {n : ℕ} (hn : 9 ≤ n) :
    psiSubThetaTailCoeff ((2 : ℝ) ^ (n + 1)) < psiSubThetaTailCoeff ((2 : ℝ) ^ n) := by
  have hpos : 0 < (2 : ℝ) ^ (((n : ℝ) + 1) / 3) := by positivity
  suffices h : 0 < (2 : ℝ) ^ (((n : ℝ) + 1) / 3) *
      (psiSubThetaTailCoeff ((2 : ℝ) ^ n) - psiSubThetaTailCoeff ((2 : ℝ) ^ (n + 1))) from
    sub_pos.mp (pos_of_mul_pos_right h hpos.le)
  rw [two_rpow_mul_sub_psiSubThetaTailCoeff_two_pow (by omega)]
  have hfac {k : ℕ} (hk : 4 ≤ k) : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1 :=
    sub_nonneg.mpr <| one_le_rpow one_le_two <| sub_nonneg.mpr <|
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k))
  have hge : ∑ k ∈ Icc (4 : ℕ) 9,
        (2 : ℝ) ^ ((10 : ℝ) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) ≤
      ∑ k ∈ Icc 4 n, (2 : ℝ) ^ (((n : ℝ) + 1) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) := by
    calc ∑ k ∈ Icc (4 : ℕ) 9, (2 : ℝ) ^ ((10 : ℝ) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1)
        ≤ ∑ k ∈ Icc (4 : ℕ) 9,
            (2 : ℝ) ^ (((n : ℝ) + 1) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hfac' := hfac (mem_Icc.mp hk).1
          have h10 : (10 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 10 ≤ n + 1)
          gcongr
          exact one_le_two
      _ ≤ ∑ k ∈ Icc 4 n,
            (2 : ℝ) ^ (((n : ℝ) + 1) / k) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / k) - 1) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn) fun k hk _ ↦
            mul_nonneg (by positivity) (hfac (mem_Icc.mp hk).1)
  linarith [two_lt_sum_Icc_four_nine_term]

/-- Monotonicity of `psiSubThetaTailCoeff` along powers of `2` for `9 ≤ m ≤ n`. -/
theorem psiSubThetaTailCoeff_two_pow_anti {m n : ℕ} (hm : 9 ≤ m) (hmn : m ≤ n) :
    psiSubThetaTailCoeff ((2 : ℝ) ^ n) ≤ psiSubThetaTailCoeff ((2 : ℝ) ^ m) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact (psiSubThetaTailCoeff_two_pow_succ_lt (hm.trans hmk)).le.trans ih

private lemma psiSubThetaTailCoeff_two_pow_eight_lt :
    psiSubThetaTailCoeff ((2 : ℝ) ^ 8) < 16 / 5 := by
  -- Expand the sum over `Icc 4 8` and bound each term `2 ^ (8 / k - 8 / 3)` from above.
  have hsum : psiSubThetaTailCoeff ((2 : ℝ) ^ 8) =
      1 + ((2 : ℝ) ^ (-(2 / 3 : ℝ)) + (2 : ℝ) ^ (-(16 / 15 : ℝ)) + (2 : ℝ) ^ (-(4 / 3 : ℝ)) +
        (2 : ℝ) ^ (-(32 / 21 : ℝ)) + (2 : ℝ) ^ (-(5 / 3 : ℝ))) := by
    have hIcc : Icc (4 : ℕ) 8 = {4, 5, 6, 7, 8} := by decide
    rw [psiSubThetaTailCoeff_two_pow (by norm_num), hIcc]
    norm_num
    ring
  have bound {e u : ℝ} {p q : ℕ} (hq : q ≠ 0) (hu : 0 ≤ u) (he : e ≤ -(p : ℝ) / q)
      (hnum : 1 < u ^ q * (2 : ℝ) ^ p) : (2 : ℝ) ^ e < u :=
    (rpow_le_rpow_of_exponent_le one_le_two he).trans_lt
      ((rpow_neg_div_lt_iff zero_lt_two hu hq).2 hnum)
  have h4 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) < 63 / 100 :=
    bound (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (2 : ℝ) ^ (-(16 / 15 : ℝ)) < 48 / 100 :=
    bound (p := 16) (q := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) < 40 / 100 :=
    bound (p := 4) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : (2 : ℝ) ^ (-(32 / 21 : ℝ)) < 36 / 100 :=
    bound (p := 3) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : (2 : ℝ) ^ (-(5 / 3 : ℝ)) < 32 / 100 :=
    bound (p := 5) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma lt_psiSubThetaTailCoeff_two_pow_nine :
    (16 : ℝ) / 5 < psiSubThetaTailCoeff ((2 : ℝ) ^ 9) := by
  -- Expand the sum over `Icc 4 9` and bound each term `2 ^ (9 / k - 9 / 3)` from below.
  have hsum : psiSubThetaTailCoeff ((2 : ℝ) ^ 9) =
      1 + ((2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (-(6 / 5 : ℝ)) + (2 : ℝ) ^ (-(3 / 2 : ℝ)) +
        (2 : ℝ) ^ (-(12 / 7 : ℝ)) + (2 : ℝ) ^ (-(15 / 8 : ℝ)) + 1 / 4) := by
    rw [psiSubThetaTailCoeff_two_pow (by norm_num), Icc_four_nine_eq]
    norm_num
    ring
  have bound {e u : ℝ} {p q : ℕ} (hq : q ≠ 0) (hu : 0 ≤ u) (he : -(p : ℝ) / q ≤ e)
      (hnum : u ^ q * (2 : ℝ) ^ p < 1) : u < (2 : ℝ) ^ e :=
    ((lt_rpow_neg_div_iff zero_lt_two hu hq).2 hnum).trans_le
      (rpow_le_rpow_of_exponent_le one_le_two he)
  have h4 : (19 : ℝ) / 32 < (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    bound (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (43 : ℝ) / 100 < (2 : ℝ) ^ (-(6 / 5 : ℝ)) :=
    bound (p := 6) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (353 : ℝ) / 1000 < (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    bound (p := 3) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : (304 : ℝ) / 1000 < (2 : ℝ) ^ (-(12 / 7 : ℝ)) :=
    bound (p := 12) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : (27 : ℝ) / 100 < (2 : ℝ) ^ (-(15 / 8 : ℝ)) :=
    bound (p := 15) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Sharpness of the threshold `n = 9` in `psiSubThetaTailCoeff_two_pow_succ_lt`:
at `n = 8`, `psiSubThetaTailCoeff (2 ^ 8) < psiSubThetaTailCoeff (2 ^ 9)`. -/
theorem psiSubThetaTailCoeff_two_pow_eight_lt_two_pow_nine :
    psiSubThetaTailCoeff ((2 : ℝ) ^ 8) < psiSubThetaTailCoeff ((2 : ℝ) ^ 9) :=
  psiSubThetaTailCoeff_two_pow_eight_lt.trans lt_psiSubThetaTailCoeff_two_pow_nine

/-- The uniform dyadic upper envelope
`F(X) = max (f X) (f (2 ^ (⌊log X / log 2⌋₊ + 1)))` bounding `psiSubThetaTailCoeff x`
for all `x ≥ X` once `X ≥ 2 ^ 8`. -/
noncomputable def psiSubThetaTailBound (X : ℝ) : ℝ :=
  max (psiSubThetaTailCoeff X) (psiSubThetaTailCoeff ((2 : ℝ) ^ (⌊log X / log 2⌋₊ + 1)))

/-- Definitional equation for `psiSubThetaTailBound`. -/
theorem psiSubThetaTailBound_def (X : ℝ) :
    psiSubThetaTailBound X =
      max (psiSubThetaTailCoeff X) (psiSubThetaTailCoeff ((2 : ℝ) ^ (⌊log X / log 2⌋₊ + 1))) :=
  (rfl)

/-- Exponential evaluation of `psiSubThetaTailBound`:
`psiSubThetaTailBound (exp b) = max (f (exp b)) (f (2 ^ (⌊b / log 2⌋₊ + 1)))`. -/
theorem psiSubThetaTailBound_exp (b : ℝ) :
    psiSubThetaTailBound (exp b) =
      max (psiSubThetaTailCoeff (exp b))
        (psiSubThetaTailCoeff ((2 : ℝ) ^ (⌊b / log 2⌋₊ + 1))) := by
  rw [psiSubThetaTailBound_def, log_exp]

/-- `psiSubThetaTailBound X ≥ 0` for every real `X`. -/
@[simp]
theorem psiSubThetaTailBound_nonneg (X : ℝ) : 0 ≤ psiSubThetaTailBound X := by
  rw [psiSubThetaTailBound_def]
  exact le_max_of_le_right (psiSubThetaTailCoeff_nonneg (by positivity))

/-- `psiSubThetaTailCoeff X ≤ psiSubThetaTailBound X` for every real `X`. -/
theorem psiSubThetaTailCoeff_le_psiSubThetaTailBound_self (X : ℝ) :
    psiSubThetaTailCoeff X ≤ psiSubThetaTailBound X := by
  rw [psiSubThetaTailBound_def]
  exact le_max_left _ _

/-- Uniform bound on `psiSubThetaTailCoeff`: for every `X ≥ 2 ^ 8` and every `x ≥ X`,
`psiSubThetaTailCoeff x ≤ psiSubThetaTailBound X`. -/
theorem psiSubThetaTailCoeff_le_psiSubThetaTailBound {X x : ℝ} (hX : (2 : ℝ) ^ 8 ≤ X)
    (hXx : X ≤ x) :
    psiSubThetaTailCoeff x ≤ psiSubThetaTailBound X := by
  set m := ⌊Real.logb 2 X⌋₊
  set n := ⌊Real.logb 2 x⌋₊
  have hm8 : 8 ≤ m :=
    (Real.le_natFloor_logb_iff_pow_le one_lt_two (by positivity) (by norm_num)).2 hX
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ one_le_two) hX
  have hx1 : 1 ≤ x := hX1.trans hXx
  have hmn : m ≤ n := Nat.floor_mono (Real.logb_le_logb_of_le one_lt_two (by positivity) hXx)
  have hXmem : X ∈ Set.Ico ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) :=
    Real.mem_Ico_pow_natFloor_logb one_lt_two hX1
  have hxmem : x ∈ Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) :=
    Real.mem_Ico_pow_natFloor_logb one_lt_two hx1
  rw [psiSubThetaTailBound_def, ← Real.logb]
  rcases hmn.eq_or_lt with hEq | hLt
  · rw [← hEq] at hxmem
    exact le_max_of_le_left
      (antitoneOn_psiSubThetaTailCoeff_Ico_two_pow m hXmem hxmem hXx)
  · have h2n_mem : (2 : ℝ) ^ n ∈ Set.Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) :=
      ⟨le_rfl, pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n)⟩
    refine le_max_of_le_right ?_
    calc psiSubThetaTailCoeff x
        ≤ psiSubThetaTailCoeff ((2 : ℝ) ^ n) :=
          antitoneOn_psiSubThetaTailCoeff_Ico_two_pow n h2n_mem hxmem hxmem.1
      _ ≤ psiSubThetaTailCoeff ((2 : ℝ) ^ (m + 1)) :=
          psiSubThetaTailCoeff_two_pow_anti (by omega) hLt

/-- Least-bound characterization of `psiSubThetaTailBound`: for every `X ≥ 2 ^ 8`,
`psiSubThetaTailBound X` is the least upper bound of `psiSubThetaTailCoeff` on `[X, ∞)`. -/
theorem psiSubThetaTailBound_le_iff_forall {X u : ℝ} (hX : (2 : ℝ) ^ 8 ≤ X) :
    psiSubThetaTailBound X ≤ u ↔ ∀ x, X ≤ x → psiSubThetaTailCoeff x ≤ u := by
  refine ⟨fun h x hx ↦ (psiSubThetaTailCoeff_le_psiSubThetaTailBound hX hx).trans h, fun h ↦ ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  rw [psiSubThetaTailBound_def, max_le_iff]
  refine ⟨h X le_rfl, h _ ?_⟩
  rw [← Real.logb]
  exact (Real.lt_pow_natFloor_logb_add_one one_lt_two hXpos).le

/-- The uniform envelope `psiSubThetaTailBound` is antitone on `[2 ^ 8, ∞)`. -/
theorem antitoneOn_psiSubThetaTailBound :
    AntitoneOn psiSubThetaTailBound (Set.Ici ((2 : ℝ) ^ 8)) :=
  fun _ hX₁ _ hX₂ hle ↦ (psiSubThetaTailBound_le_iff_forall hX₂).mpr fun _ hx ↦
    psiSubThetaTailCoeff_le_psiSubThetaTailBound hX₁ (hle.trans hx)

/-! ### General-input transfer bounds of Broadbent, Kadiri, Lumley, Ng, and Wilk -/

/-- Cube-root tail bound of Broadbent, Kadiri, Lumley, Ng, and Wilk (Proposition 3 / Corollary 3.1):
if `θ y ≤ c * y` for all `y ≥ 2`, then for every `X ≥ 2 ^ 8` and `x ≥ X`,
`ψ x - θ x - θ √x ≤ c * psiSubThetaTailBound X * x ^ (1 / 3)`. -/
theorem psi_sub_theta_sub_theta_sqrt_le {c X x : ℝ} (hX : (2 : ℝ) ^ 8 ≤ X) (hXx : X ≤ x)
    (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) :
    ψ x - θ x - θ √x ≤ c * psiSubThetaTailBound X * x ^ ((1 : ℝ) / 3) := by
  have hx : 0 ≤ x := le_trans (le_trans (by positivity) hX) hXx
  have hc : 0 < c := pos_of_theta_le hθ
  rw [psi_sub_theta_eq_theta_sqrt_add_sum hx, add_sub_cancel_left]
  exact (sum_theta_rpow_le_mul_psiSubThetaTailCoeff_mul_rpow hx hθ).trans (by
    gcongr
    exact psiSubThetaTailCoeff_le_psiSubThetaTailBound hX hXx)

/-- General-input upper bound on `ψ - θ` (Broadbent, Kadiri, Lumley, Ng, and Wilk,
Proposition 4, upper half): if `θ y ≤ c * y` for `y ≥ 2` and `θ y ≤ c' * y` for `y ≥ √X`, then
for every `X ≥ 2 ^ 8` and `x ≥ X`,
`ψ x - θ x ≤ c' * √x + c * psiSubThetaTailBound X * x ^ (1 / 3)`. -/
theorem psi_sub_theta_le_mul_sqrt_add_mul_psiSubThetaTailBound_mul_rpow {c c' X x : ℝ}
    (hX : (2 : ℝ) ^ 8 ≤ X) (hXx : X ≤ x) (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y)
    (hθ' : ∀ y, √X ≤ y → θ y ≤ c' * y) :
    ψ x - θ x ≤ c' * √x + c * psiSubThetaTailBound X * x ^ ((1 : ℝ) / 3) := by
  have h1 : θ √x ≤ c' * √x := hθ' √x (sqrt_le_sqrt hXx)
  have h2 := psi_sub_theta_sub_theta_sqrt_le hX hXx hθ
  linarith

/-- Global linear upper bound on `θ` from a finite-range verification `θ y ≤ y` on `[2, x₁]`
and a `ψ`-bound `ψ y ≤ c * y` on `[x₁, ∞)` with `1 ≤ c` (Broadbent, Kadiri, Lumley, Ng, and Wilk,
Lemma 11, upper half). -/
theorem theta_le_of_theta_le_self_of_psi_le {c x₁ x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x)
    (hθ : ∀ y, 2 ≤ y → y ≤ x₁ → θ y ≤ y) (hψ : ∀ y, x₁ ≤ y → ψ y ≤ c * y) :
    θ x ≤ c * x := by
  rcases le_or_gt x x₁ with hxx₁ | hx₁x
  · rcases lt_or_ge x 2 with hx2 | hx2
    · rw [theta_eq_zero_of_lt_two hx2]
      exact mul_nonneg (by linarith) hx
    · exact (hθ x hx2 hxx₁).trans (by nlinarith)
  · exact (theta_le_psi x).trans (hψ x hx₁x.le)

/-- The square-root coefficient in Theorem 5 of Broadbent, Kadiri, Lumley, Ng, and Wilk:
`1 + ε (log x₁)` for `b ≤ 2 * log x₁` and `1 + ε (b / 2)` otherwise. -/
noncomputable def psiSubThetaSqrtCoeff (ε : ℝ → ℝ) (x₁ b : ℝ) : ℝ :=
  if b ≤ 2 * log x₁ then 1 + ε (log x₁) else 1 + ε (b / 2)

/-- Evaluation of `psiSubThetaSqrtCoeff` in the small-`b` regime `b ≤ 2 * log x₁`. -/
@[simp]
theorem psiSubThetaSqrtCoeff_of_le {ε : ℝ → ℝ} {x₁ b : ℝ} (h : b ≤ 2 * log x₁) :
    psiSubThetaSqrtCoeff ε x₁ b = 1 + ε (log x₁) := by
  simp [psiSubThetaSqrtCoeff, h]

/-- Evaluation of `psiSubThetaSqrtCoeff` in the large-`b` regime `2 * log x₁ < b`. -/
@[simp]
theorem psiSubThetaSqrtCoeff_of_lt {ε : ℝ → ℝ} {x₁ b : ℝ} (h : 2 * log x₁ < b) :
    psiSubThetaSqrtCoeff ε x₁ b = 1 + ε (b / 2) := by
  simp [psiSubThetaSqrtCoeff, h.not_ge]

/-- Maximum-argument evaluation of `psiSubThetaSqrtCoeff`:
`psiSubThetaSqrtCoeff ε x₁ b = 1 + ε (max (log x₁) (b / 2))`. -/
theorem psiSubThetaSqrtCoeff_eq_one_add_error_max (ε : ℝ → ℝ) (x₁ b : ℝ) :
    psiSubThetaSqrtCoeff ε x₁ b = 1 + ε (max (log x₁) (b / 2)) := by
  rcases le_or_gt b (2 * log x₁) with h | h
  · rw [psiSubThetaSqrtCoeff_of_le h, max_eq_left (by linarith)]
  · rw [psiSubThetaSqrtCoeff_of_lt h, max_eq_right (by linarith)]

/-- The cube-root coefficient `(1 + ε (log x₁)) * psiSubThetaTailBound (exp b)` in Theorem 5 of
Broadbent, Kadiri, Lumley, Ng, and Wilk. -/
noncomputable def psiSubThetaCbrtCoeff (ε : ℝ → ℝ) (x₁ b : ℝ) : ℝ :=
  (1 + ε (log x₁)) * psiSubThetaTailBound (exp b)

/-- Definitional equation for `psiSubThetaCbrtCoeff`. -/
theorem psiSubThetaCbrtCoeff_def (ε : ℝ → ℝ) (x₁ b : ℝ) :
    psiSubThetaCbrtCoeff ε x₁ b = (1 + ε (log x₁)) * psiSubThetaTailBound (exp b) := (rfl)

/-- Nonnegativity of `psiSubThetaCbrtCoeff` when `0 ≤ 1 + ε (log x₁)`. -/
theorem psiSubThetaCbrtCoeff_nonneg {ε : ℝ → ℝ} {x₁ : ℝ}
    (hε : 0 ≤ 1 + ε (log x₁)) (b : ℝ) :
    0 ≤ psiSubThetaCbrtCoeff ε x₁ b := by
  rw [psiSubThetaCbrtCoeff_def]
  exact mul_nonneg hε (psiSubThetaTailBound_nonneg _)

/-- General-input `ψ - θ` upper bound from a `ψ`-table and a finite verification on `[2, x₁]`
(Broadbent, Kadiri, Lumley, Ng, and Wilk, Theorem 5): given `8 * log 2 ≤ b`
(for which `b ≥ 6` suffices), `ε (log x₁) ≥ 0`, the finite verification `θ y ≤ y` on `[2, x₁]`,
the `ψ`-bound `ψ y ≤ (1 + ε (log x₁)) * y` on `[x₁, ∞)`, and (when `2 * log x₁ < b`)
`ψ y ≤ (1 + ε (b / 2)) * y` on `[exp (b / 2), ∞)`, every `x ≥ exp b` satisfies
`ψ x - θ x ≤ psiSubThetaSqrtCoeff ε x₁ b * √x + psiSubThetaCbrtCoeff ε x₁ b * x ^ (1 / 3)`. -/
theorem psi_sub_theta_le_of_exp_le_of_psi_le_mul {ε : ℝ → ℝ} {x₁ b x : ℝ}
    (hb : 8 * log 2 ≤ b) (hbx : exp b ≤ x)
    (hε : 0 ≤ ε (log x₁))
    (hθ : ∀ y, 2 ≤ y → y ≤ x₁ → θ y ≤ y)
    (hψ₁ : ∀ y, x₁ ≤ y → ψ y ≤ (1 + ε (log x₁)) * y)
    (hψ₂ : 2 * log x₁ < b → ∀ y, exp (b / 2) ≤ y → ψ y ≤ (1 + ε (b / 2)) * y) :
    ψ x - θ x ≤
      psiSubThetaSqrtCoeff ε x₁ b * √x + psiSubThetaCbrtCoeff ε x₁ b * x ^ ((1 : ℝ) / 3) := by
  have hX : (2 : ℝ) ^ 8 ≤ exp b := by
    calc (2 : ℝ) ^ 8
        = exp (log ((2 : ℝ) ^ (8 : ℕ))) := (exp_log (by positivity)).symm
      _ = exp (8 * log 2) := by rw [log_pow]; norm_num
      _ ≤ exp b := exp_le_exp.mpr hb
  have hθ_all : ∀ y, 2 ≤ y → θ y ≤ (1 + ε (log x₁)) * y := fun y hy ↦
    theta_le_of_theta_le_self_of_psi_le (by linarith) (by linarith) hθ hψ₁
  rw [psiSubThetaCbrtCoeff_def]
  refine psi_sub_theta_le_mul_sqrt_add_mul_psiSubThetaTailBound_mul_rpow hX hbx hθ_all fun y hy ↦ ?_
  rcases le_or_gt b (2 * log x₁) with hble | hblt
  · rw [psiSubThetaSqrtCoeff_of_le hble]
    exact theta_le_mul_of_nonneg (le_trans (sqrt_nonneg _) hy) hθ_all
  · rw [psiSubThetaSqrtCoeff_of_lt hblt]
    rw [← exp_half] at hy
    exact (theta_le_psi y).trans (hψ₂ hblt y hy)

/-- Upper bound on `ψ x - θ x` from Costa Pereira's inequality
`Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi` and a global bound `ψ y ≤ c₀ * y` on `[2, ∞)`:
for `0 < X ≤ x`, `ψ x - θ x ≤ c₀ * (X ^ (-1 / 2) + X ^ (-2 / 3) + X ^ (-4 / 5)) * x`. -/
theorem psi_sub_theta_le_mul_rpow_sum_mul {c₀ X x : ℝ} (hX : 0 < X) (hXx : X ≤ x)
    (hψ : ∀ y, 2 ≤ y → ψ y ≤ c₀ * y) :
    ψ x - θ x ≤
      c₀ * (X ^ (-(1 : ℝ) / 2) + X ^ (-(2 : ℝ) / 3) + X ^ (-(4 : ℝ) / 5)) * x := by
  have hx : 0 ≤ x := hX.le.trans hXx
  have hc₀ : 0 < c₀ := pos_of_psi_le hψ
  have key {p s : ℝ} (hs : s ≤ 0) (hps : s + 1 = p) : x ^ p ≤ X ^ s * x :=
    hps ▸ rpow_add_one_le_rpow_mul hX hXx hs
  have h2 : √x ≤ X ^ (-(1 : ℝ) / 2) * x :=
    sqrt_eq_rpow x ▸ key (by norm_num) (by norm_num)
  have h3 : x ^ ((1 : ℝ) / 3) ≤ X ^ (-(2 : ℝ) / 3) * x := key (by norm_num) (by norm_num)
  have h5 : x ^ ((1 : ℝ) / 5) ≤ X ^ (-(4 : ℝ) / 5) * x := key (by norm_num) (by norm_num)
  linarith [psi_sub_mul_le_theta hψ hx,
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h3) h5) hc₀.le]

/-- Lower transfer from `ψ` to `θ` at an exponential cutoff `exp b` (Broadbent, Kadiri, Lumley,
Ng, and Wilk, Lemma 11, lower half): from `a * x ≤ ψ x` and `ψ y ≤ c₀ * y` on `[2, ∞)`,
`(a - c₀ * (exp (-b / 2) + exp (-2 * b / 3) + exp (-4 * b / 5))) * x ≤ θ x` for `exp b ≤ x`. -/
theorem mul_le_theta_of_exp_le_of_le_psi {a c₀ b x : ℝ} (hbx : exp b ≤ x)
    (hψ : ∀ y, 2 ≤ y → ψ y ≤ c₀ * y) (hψx : a * x ≤ ψ x) :
    (a - c₀ * (exp (-b / 2) + exp (-(2 * b) / 3) + exp (-(4 * b) / 5))) * x ≤ θ x := by
  have h := psi_sub_theta_le_mul_rpow_sum_mul (exp_pos b) hbx hψ
  have hexp (r t : ℝ) (hrt : b * r = t) : exp b ^ r = exp t := by rw [← exp_mul, hrt]
  rw [hexp _ (-b / 2) (by ring), hexp _ (-(2 * b) / 3) (by ring),
    hexp _ (-(4 * b) / 5) (by ring)] at h
  linarith

/-! ### Intervals, and the prime-power mass against a character-sum margin -/

section Interval

open scoped ArithmeticFunction.vonMangoldt

/-- For `y ≤ x`, `ψ(x) - ψ(y)` is the sum of `Λ(n)` over the integers `y < n ≤ x`. -/
theorem psi_sub_psi_eq_sum_Ioc {y x : ℝ} (hyx : y ≤ x) :
    ψ x - ψ y = ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, Λ n := by
  rw [psi, psi, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx), add_sub_cancel_left]

/-- For `y ≤ x`, `θ(x) - θ(y)` is the sum of `log p` over the primes `y < p ≤ x`. -/
theorem theta_sub_theta_eq_sum_Ioc {y x : ℝ} (hyx : y ≤ x) :
    θ x - θ y = ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, log p := by
  rw [theta, theta, sum_filter, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx), add_sub_cancel_left]

/-- **Replacing `Λ` by `log` at the primes costs the prime-power mass.** For `y ≤ x` and
coefficients `b` of norm at most `1` at the integers `y < n ≤ x`, the sum of `Λ(n) b(n)` over these
integers differs from the sum of `(log p) b(p)` over the primes `y < p ≤ x` by at most
`(ψ(x) - θ(x)) - (ψ(y) - θ(y))`, the von Mangoldt mass of the proper prime powers in `(y, x]`. -/
theorem norm_sum_Ioc_vonMangoldt_smul_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℕ → E} {y x : ℝ} (hyx : y ≤ x)
    (hb : ∀ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, Λ n • b n -
        ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, log p • b p‖ ≤
      ψ x - θ x - (ψ y - θ y) := by
  have hprime : ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, log p • b p =
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, Λ p • b p :=
    sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
  have hθ : θ x - θ y = ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, Λ p := by
    rw [theta_sub_theta_eq_sum_Ioc hyx]
    exact sum_congr rfl fun p hp ↦
      (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2).symm
  have h1 := sum_filter_add_sum_filter_not (Ioc ⌊y⌋₊ ⌊x⌋₊) Nat.Prime fun n ↦ Λ n • b n
  have h2 := sum_filter_add_sum_filter_not (Ioc ⌊y⌋₊ ⌊x⌋₊) Nat.Prime fun n ↦ Λ n
  rw [← psi_sub_psi_eq_sum_Ioc hyx, ← hθ] at h2
  rw [hprime, ← h1, add_sub_cancel_left]
  calc ‖∑ n ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun n ↦ ¬n.Prime), Λ n • b n‖
      ≤ ∑ n ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun n ↦ ¬n.Prime), ‖Λ n • b n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun n ↦ ¬n.Prime), Λ n := sum_le_sum fun n hn ↦ by
        rw [norm_smul, norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (hb n (mem_filter.1 hn).1)
    _ = ψ x - θ x - (ψ y - θ y) := by linarith

/-- For `k ≥ k₀ = 2 · 10 ^ 10`, `(log k / log 2) k ^ (1 / 3) ≤ 35 k / 7290000`: the quotient
`log k / k ^ (2 / 3)` decreases beyond `exp (3 / 2)`, and at `k₀` one has `log k₀ ≤ 35 log 2` and
`k₀ ^ (2 / 3) ≥ 2700 ^ 2 = 7290000`. -/
private theorem log_div_log_two_mul_rpow_le {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    log k / log 2 * k ^ ((1 : ℝ) / 3) ≤ 35 * (k / 7290000) := by
  have hk₀ : (0 : ℝ) < 2 * 10 ^ 10 := by positivity
  have hk0 : 0 < k := hk₀.trans_le hk
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlogk₀ : log (2 * 10 ^ 10) ≤ 35 * log 2 := by
    have h := log_le_log hk₀ (by norm_num : (2 : ℝ) * 10 ^ 10 ≤ 2 ^ 35)
    rwa [log_pow, Nat.cast_ofNat] at h
  have hexp : exp ((2 : ℝ) / 3)⁻¹ ≤ 2 * 10 ^ 10 :=
    calc exp ((2 : ℝ) / 3)⁻¹ ≤ exp (1 + 1) := exp_le_exp.2 (by norm_num)
      _ = exp 1 * exp 1 := exp_add 1 1
      _ ≤ 3 * 3 := by nlinarith [exp_one_lt_three, exp_pos 1]
      _ ≤ 2 * 10 ^ 10 := by norm_num
  have h2700 : ((2700 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = 2700 ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast]
    norm_num
  have hk₀23 : (7290000 : ℝ) ≤ (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) :=
    calc (7290000 : ℝ) = 2700 ^ 2 := by norm_num
      _ = ((2700 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) := h2700.symm
      _ ≤ (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) :=
          rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  have hanti : log k / k ^ ((2 : ℝ) / 3) ≤ log (2 * 10 ^ 10) / (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) :=
    log_div_self_rpow_antitoneOn (by norm_num) (Set.mem_Ici.2 hexp)
      (Set.mem_Ici.2 (hexp.trans hk)) hk
  have hk13 : k ^ ((1 : ℝ) / 3) = k / k ^ ((2 : ℝ) / 3) := by
    rw [eq_div_iff (rpow_pos_of_pos hk0 _).ne', ← rpow_add hk0]
    norm_num
  have h2 : log k / log 2 * k ^ ((1 : ℝ) / 3) = log k / k ^ ((2 : ℝ) / 3) * k / log 2 := by
    rw [hk13]
    ring
  rw [h2, div_le_iff₀ hl2]
  calc log k / k ^ ((2 : ℝ) / 3) * k
      ≤ log (2 * 10 ^ 10) / (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) * k :=
        mul_le_mul_of_nonneg_right hanti hk0.le
    _ ≤ 35 * log 2 / 7290000 * k :=
        mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hlogk₀ (by norm_num) hk₀23)
          hk0.le
    _ = 35 * (k / 7290000) * log 2 := by ring

/-- **An explicit bound for the prime-power mass.** For `k ≥ 2 · 10 ^ 10`,
`ψ(k) - θ(k) < (367 / 8000000) k`. From `θ(t) ≤ 2 t`,
`ψ(k) - θ(k) ≤ 2 (√k + (log k / log 2) k ^ (1 / 3))`, and beyond `k₀ = 2 · 10 ^ 10` this is at most
`2 (1 / 140000 + 35 / 7290000) k`. -/
theorem psi_sub_theta_lt_mul_of_two_mul_ten_pow_le {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    ψ k - θ k < 367 / 8000000 * k := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have hlog4 : log 4 ≤ 2 := by
    rw [h42, log_pow, Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hθ : ∀ y : ℝ, 2 ≤ y → θ y ≤ 2 * y := fun y hy ↦
    (theta_le_log4_mul_x (by linarith)).trans (mul_le_mul_of_nonneg_right hlog4 (by linarith))
  have hs : (140000 : ℝ) ≤ √k := (le_sqrt' (by norm_num)).2 (by linarith)
  have hsqrt : √k ≤ k / 140000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_self_sqrt hk0.le, sqrt_nonneg k]
  have hmax : max (log k / log 2 - 2) 0 ≤ log k / log 2 :=
    max_le (by linarith) (div_nonneg (log_nonneg (by linarith)) hl2.le)
  have h3 : 0 ≤ k ^ ((1 : ℝ) / 3) := rpow_nonneg hk0.le _
  calc ψ k - θ k ≤ 2 * (√k + max (log k / log 2 - 2) 0 * k ^ ((1 : ℝ) / 3)) :=
        psi_sub_theta_le_of_theta_le hk0.le hθ
    _ ≤ 2 * (k / 140000 + 35 * (k / 7290000)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsqrt
          ((mul_le_mul_of_nonneg_right hmax h3).trans (log_div_log_two_mul_rpow_le hk)))
          zero_le_two
    _ < 367 / 8000000 * k := by linarith

/-- For `k ≥ 2 · 10 ^ 10`, the von Mangoldt mass `M = (ψ(k) - θ(k)) - (ψ(k / 2) - θ(k / 2))` of
the proper prime powers in `(k / 2, k]` is less than `((1 - 3 ε) / 8 - 0.1239) k` with
`ε = 0.002811`; the constant is `367 / 8000000`. -/
theorem psi_sub_theta_sub_psi_sub_theta_half_lt {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    ψ k - θ k - (ψ (k / 2) - θ (k / 2)) < ((1 - 3 * 0.002811) / 8 - 0.1239) * k := by
  have h := psi_sub_theta_lt_mul_of_two_mul_ten_pow_le hk
  have hc : ((1 - 3 * 0.002811) / 8 - 0.1239 : ℝ) = 367 / 8000000 := by norm_num
  rw [hc]
  linarith [theta_le_psi (k / 2)]

/-- **Prime powers do not erase the character-sum margin.** Let `k ≥ 2 · 10 ^ 10` and let `b` have
norm at most `1` at the integers `k / 2 < n ≤ k`. If the sum `P` of `(log p) b(p)` over the primes
`k / 2 < p ≤ k` has `‖P‖ ≥ (1 - 3 ε) k / 8` with `ε = 0.002811`, then the sum `V` of `Λ(n) b(n)`
over the integers `k / 2 < n ≤ k` has `‖V‖ > 0.1239 k`. The bound on `b` is used at the proper
prime powers. -/
theorem lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {b : ℕ → E} {k : ℝ}
    (hk : 2 * 10 ^ 10 ≤ k) (hb : ∀ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, ‖b n‖ ≤ 1)
    (hP : (1 - 3 * 0.002811) * k / 8 ≤
      ‖∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, log p • b p‖) :
    0.1239 * k < ‖∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, Λ n • b n‖ := by
  have hk0 : (0 : ℝ) ≤ k := le_trans (by positivity) hk
  have h1 := norm_sum_Ioc_vonMangoldt_smul_sub_le (half_le_self hk0) hb
  have h2 := psi_sub_theta_sub_psi_sub_theta_half_lt hk
  have h3 := norm_sub_norm_le
    (∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, log p • b p)
    (∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, Λ n • b n)
  rw [norm_sub_rev] at h3
  linarith

/-- The margin statement for complex coefficients, with the weights written as products. -/
example {b : ℕ → ℂ} {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) (hb : ∀ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, ‖b n‖ ≤ 1)
    (hP : (1 - 3 * 0.002811) * k / 8 ≤
      ‖∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, b p * (log p : ℂ)‖) :
    0.1239 * k < ‖∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, b n * (Λ n : ℂ)‖ := by
  have h := lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime hk hb
    (by simpa only [Complex.real_smul, mul_comm (Complex.ofReal _)] using hP)
  simpa only [Complex.real_smul, mul_comm (Complex.ofReal _)] using h

end Interval

end Chebyshev
