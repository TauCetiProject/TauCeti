/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ThetaTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
import TauCeti.NumberTheory.Harmonic.Remainder

/-!
# Büthe's positivity transfer: `θ(t) ≤ t` gives `π(x) < li x`

If the Chebyshev function `θ` stays below the identity on `[10, x]`, then the prime-counting
function `π(x) = Nat.primeCounting ⌊x⌋₊` is strictly smaller than the unoffset logarithmic integral
`li x = TauCeti.Real.li x`. This is how a verification of `θ(t) < t` up to a height turns into the
inequality `π(t) < li t` up to the same height, the sign of `li - π` that explicit bounds in the
normalisation of `li` start from.

The proof splits at `10`. On `[3 / 2, 10)` no hypothesis is needed: `π` vanishes below `2` while
`li` is positive from `3 / 2` on, and above `2` `li` is increasing while `π` only jumps at
`2, 3, 5, 7`, where `li 2 > 1`, `li 3 > 2`, `li 5 > 3` and `li 7 > 4`. From
`10` on, the difference form of the remainder identity with `li`
(`Chebyshev.primeCounting_sub_li_sub_primeCounting_sub_li_eq`) reads
`li x - π(x) = (x - θ(x)) / log x + ∫ t in 10..x, (t - θ(t)) / (t log² t) - A(10)` with
`A(10) = π(10) - li 10 + (10 - θ(10)) / log 10`. The first two terms are nonnegative under the
hypothesis, and `A(10) = 4 - li 10 + (10 - log 210) / log 10 < 0`, since `li 10 > 6.15` while
`4 + (10 - log 210) / log 10 < 6.03`.

The decimal values of `li` come from partial sums of its series
(`TauCeti.Real.le_li_of_le_log`), with Mathlib's decimal bounds for `log 2`, `log 3`, `log 5`
and Tau Ceti's `γ > 0.57721` (`TauCeti.eulerMascheroniConstant_gt_d5`).

## Main results

* `Chebyshev.primeCounting_lt_li_of_theta_le`: if `3 / 2 ≤ x` and `θ(t) ≤ t` for every
  `t ∈ [10, x]`, then `π(x) < li x`.

## References

* J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018), §6, Lemma 3 (second
  part). The source's proof prints `π(10) - li 10 + (10 - θ(10)) / log 10 > 0.1`, which is false
  for the principal-value `li` (the quantity is `-0.1448…`); its negative `-A(10)` is positive,
  and that is the inequality used here.
-/

public section

open Set
open scoped Chebyshev Nat.Prime

namespace Chebyshev

open Real (log)
open TauCeti.Real (li le_li_of_le_log)

/-- `li 2 > 1`, from `li 2 - γ ≥ 0.4679475` and `γ > 0.57721`. -/
private theorem one_lt_li_two : 1 < li 2 := by
  linarith [TauCeti.eulerMascheroniConstant_gt_d5,
    TauCeti.Real.le_li_two_sub_eulerMascheroniConstant]

/-- A decimal lower bound for `li x` from a decimal lower bound `L ≤ log x`, using
`log L ≥ 1 - 1 / L`, `γ > 0.57721` and the first `N` terms of the series of `li`. -/
private theorem le_li_of_le_log_of_one_sub_inv {x L : ℝ} (hL : 0 < L) (hLx : L ≤ log x)
    (N : ℕ) :
    0.57721 + (1 - L⁻¹) +
        ∑ n ∈ Finset.range N, L ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1).factorial : ℝ)) ≤ li x := by
  linarith [le_li_of_le_log hL hLx N, Real.one_sub_inv_le_log_of_pos hL,
    TauCeti.eulerMascheroniConstant_gt_d5]

private theorem two_lt_li_three : 2 < li 3 := by
  have h := le_li_of_le_log_of_one_sub_inv (x := 3) (L := 1.0986) (by norm_num)
    (by linarith [Real.log_three_gt_d9]) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem three_lt_li_five : 3 < li 5 := by
  have h := le_li_of_le_log_of_one_sub_inv (x := 5) (L := 1.6094) (by norm_num)
    (by linarith [Real.log_five_gt_d9]) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `log 7 ≥ 3 log 2 - 1 / 7`, from `log (8 / 7) ≤ 8 / 7 - 1`. -/
private theorem three_mul_log_two_sub_le_log_seven : 3 * log 2 - 1 / 7 ≤ log 7 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    Real.log_pow] at h
  push_cast at h
  linarith

private theorem four_lt_li_seven : 4 < li 7 := by
  have h := le_li_of_le_log_of_one_sub_inv (x := 7) (L := 1.9365) (by norm_num)
    (by linarith [Real.log_two_gt_d9, three_mul_log_two_sub_le_log_seven]) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `log 10 ≥ 2.302585`, from `log 10 = log 2 + log 5`. -/
private theorem le_log_ten : (2.302585 : ℝ) ≤ log 10 := by
  rw [Real.log_ten_eq]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

/-- `li 10 > 6.15`. -/
private theorem lt_li_ten : 6.15 < li 10 := by
  -- At `L = 2.302585` the bound `log L ≥ 1 - 1 / L` is too weak, so it is applied to `L / 2`
  -- after splitting off `log 2`.
  have hlogL : log 2 + (1 - (2.302585 / 2 : ℝ)⁻¹) ≤ log 2.302585 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2.302585 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have h := le_li_of_le_log (by norm_num) le_log_ten 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h hlogL
  linarith [Real.log_two_gt_d9, TauCeti.eulerMascheroniConstant_gt_d5]

/-- `θ(10) = log 210`, the logarithm of the primorial `2 · 3 · 5 · 7`. -/
private theorem theta_ten : θ 10 = log 210 := by
  rw [theta_eq_log_primorial, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num,
    show primorial 10 = 210 by decide]
  norm_num

/-- `log 210 ≥ 3 log 2 + 2 log 5 + 1 - 20 / 21`, from `210 = 200 · (21 / 20)` and
`log (21 / 20) ≥ 1 - 20 / 21`. -/
private theorem le_log_two_hundred_ten :
    3 * log 2 + 2 * log 5 + (1 - 20 / 21) ≤ log 210 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
  have h210 : log 210 = 3 * log 2 + 2 * log 5 + log (21 / 20) := by
    rw [show (210 : ℝ) = 2 ^ 3 * 5 ^ 2 * (21 / 20) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  norm_num at h
  linarith

/-- **Büthe's constant at `10` is negative**: `π(10) - li 10 + (10 - θ(10)) / log 10 < 0`. Its
value is `-0.1448…`. -/
private theorem primeCounting_ten_sub_li_ten_add_neg :
    (π ⌊(10 : ℝ)⌋₊ : ℝ) - li 10 + (10 - θ 10) / log 10 < 0 := by
  have hπ : π ⌊(10 : ℝ)⌋₊ = 4 := by
    rw [show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]
    decide
  have hθ : 5.3459 ≤ θ 10 := by
    rw [theta_ten]
    linarith [le_log_two_hundred_ten, Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hli := lt_li_ten
  rw [hπ, div_eq_mul_inv]
  have hinv : (log 10)⁻¹ ≤ 2.302585⁻¹ := inv_anti₀ (by norm_num) le_log_ten
  have hθ10 : 0 ≤ 10 - θ 10 := by
    have h256 : log 256 = 8 * log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [theta_ten]
    linarith [Real.log_le_log (by norm_num) (show (210 : ℝ) ≤ 256 by norm_num),
      Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hinv hθ10]

/-- On `[3 / 2, 10)` the prime-counting function lies strictly under `li`, with no hypothesis:
`π` vanishes below `2` and `li` is positive from `3 / 2` on; above `2`, `li` is increasing, and `π`
takes the values `1, 2, 3, 4` from `2, 3, 5, 7` on, where `li 2 > 1`, `li 3 > 2`, `li 5 > 3` and
`li 7 > 4`. -/
private theorem primeCounting_lt_li_of_lt_ten {x : ℝ} (hx : 3 / 2 ≤ x) (hx10 : x < 10) :
    (π ⌊x⌋₊ : ℝ) < li x := by
  have hx0 : 0 ≤ x := by linarith
  have hn1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hn10 : ⌊x⌋₊ < 10 := (Nat.floor_lt hx0).2 (by exact_mod_cast hx10)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  generalize ⌊x⌋₊ = n at hn1 hn10 hnx ⊢
  -- Since `li` is monotone on `(1, ∞)`, it suffices to find `2 ≤ k ≤ n` with `π(n) < li k`.
  have key (k c : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hc : π n = c) (hlt : (c : ℝ) < li k) :
      (π n : ℝ) < li x := by
    rw [hc]
    exact hlt.trans_le <| TauCeti.Real.strictMonoOn_li.monotoneOn
      (show (1 : ℝ) < k by exact_mod_cast hk) (show (1 : ℝ) < x by linarith)
      ((Nat.cast_le.2 hkn).trans hnx)
  interval_cases n
  · rw [show π 1 = 0 by decide]
    exact_mod_cast TauCeti.Real.li_pos hx
  · exact key 2 1 le_rfl le_rfl (by decide) (by exact_mod_cast one_lt_li_two)
  · exact key 3 2 (by norm_num) le_rfl (by decide) (by exact_mod_cast two_lt_li_three)
  · exact key 3 2 (by norm_num) (by norm_num) (by decide) (by exact_mod_cast two_lt_li_three)
  · exact key 5 3 (by norm_num) le_rfl (by decide) (by exact_mod_cast three_lt_li_five)
  · exact key 5 3 (by norm_num) (by norm_num) (by decide) (by exact_mod_cast three_lt_li_five)
  · exact key 7 4 (by norm_num) le_rfl (by decide) (by exact_mod_cast four_lt_li_seven)
  · exact key 7 4 (by norm_num) (by norm_num) (by decide) (by exact_mod_cast four_lt_li_seven)
  · exact key 7 4 (by norm_num) (by norm_num) (by decide) (by exact_mod_cast four_lt_li_seven)

/-- **Büthe's positivity transfer.**  If `3 / 2 ≤ x` and `θ(t) ≤ t` for every `t ∈ [10, x]`, then
`π(x) < li x`.

In particular, if `θ(t) < t` for every `t ∈ [2, T]`, then `π(t) < li t` for every `t ∈ [2, T]`.
For `x < 10` the hypothesis is vacuous and the inequality holds outright. -/
theorem primeCounting_lt_li_of_theta_le {x : ℝ} (hx : 3 / 2 ≤ x) (h : ∀ t ∈ Icc 10 x, θ t ≤ t) :
    (π ⌊x⌋₊ : ℝ) < li x := by
  rcases lt_or_ge x 10 with hx10 | hx10
  · exact primeCounting_lt_li_of_lt_ten hx hx10
  have hdiff := primeCounting_sub_li_sub_primeCounting_sub_li_eq (x₀ := 10) (by norm_num)
    (by linarith)
  have hb : (θ x - x) / log x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [h x ⟨hx10, le_rfl⟩])
      (Real.log_nonneg (by linarith))
  have hI : ∫ t in (10 : ℝ)..x, (θ t - t) / (t * log t ^ 2) ≤ 0 := by
    have h0 : 0 ≤ ∫ t in (10 : ℝ)..x, -((θ t - t) / (t * log t ^ 2)) :=
      intervalIntegral.integral_nonneg hx10 fun t ht ↦ by
        rw [← neg_div]
        exact div_nonneg (by linarith [h t ht]) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
    rw [intervalIntegral.integral_neg] at h0
    linarith
  have hA := primeCounting_ten_sub_li_ten_add_neg
  rw [show (θ 10 - 10) / log 10 = -((10 - θ 10) / log 10) by ring] at hdiff
  linarith

end Chebyshev
