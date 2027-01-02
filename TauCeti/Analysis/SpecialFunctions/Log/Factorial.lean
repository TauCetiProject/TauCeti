/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-!
# Two-sided bounds on `log ⌊x⌋!` with half-logarithmic error

For every real `x ≥ 1`,
`x log x - x - (1 / 2) log x + (1 / 2) log π ≤ log ⌊x⌋₊! ≤ x log x - x + (1 / 2) log x + 1`,
so `|log ⌊x⌋₊! - (x log x - x)| ≤ (1 / 2) log x + 1`. These are the factorial estimates entering
Chebyshev's elementary method and Mertens' first theorem, where `log ⌊x⌋₊!` is compared with
`∑_{n ≤ x} Λ(n) ⌊x / n⌋`. Mathlib's `Real.sum_log_le` and `Real.le_sum_log` bound the same sum
with a full `log x` error on each side; the bounds here halve it.

Both bounds come from Stirling's sequence `stirlingSeq n = n! / (√(2n) (n / e) ^ n)`. It
decreases from `stirlingSeq 1 = e / √2` (`Stirling.stirlingSeq'_antitone`), which gives the upper
bound `log n! ≤ n log n - n + (1 / 2) log n + 1` at every natural number `n`, and is at
least `√π` (`Stirling.le_log_factorial_stirling`), which gives the lower bound. Passing from
`n = ⌊x⌋₊` to the real `x` uses that `t log t - t` is nondecreasing on `[1, ∞)`, with increment
at most `log x` over `[n, x]`.

Separately, the elementary bound `x ^ n / n! ≤ e ^ x` for `n = ⌊x⌋₊` (a single term of the
exponential series, `Real.pow_div_factorial_le_exp`) gives `∑_{1 ≤ k ≤ x} log (x / k) ≤ x` for
every real `x ≥ 0`.

## Main results

* `Real.log_factorial_le_add_sub_mul_log`: increasing the factorial argument from `m` to `n`
  costs at most `(n - m : ℕ)` copies of `log n`.
* `Real.log_factorial_le`: `log n! ≤ n log n - n + (1 / 2) log n + 1` for every `n`.
* `Real.log_floor_factorial_le`: `log ⌊x⌋₊! ≤ x log x - x + (1 / 2) log x + 1` for `1 ≤ x`.
* `Real.le_log_floor_factorial`: `x log x - x - (1 / 2) log x + (1 / 2) log π ≤ log ⌊x⌋₊!`
  for `1 ≤ x`.
* `Real.abs_log_floor_factorial_sub_le`: `|log ⌊x⌋₊! - (x log x - x)| ≤ (1 / 2) log x + 1`
  for `1 ≤ x`.
* `Stirling.add_half_div_exp_one_pow_le_factorial_sq`: `((m + 1/2) / e) ^ (2 m + 1) ≤ (m!) ^ 2`
  for every `m`, including `m = 0`.
* `TauCeti.factorial_le_exp_one_mul_sqrt_mul_pow`: `n! ≤ e √n (n / e) ^ n` for `n ≠ 0`.
* `TauCeti.eventually_factorial_succ_mul_pow_le`: for `0 < d < e`, eventually
  `(n + 1)! d ^ (n + 1) ≤ (n + 1) ^ (n + 1)`.
* `TauCeti.tendsto_factorial_mul_div_pow_atTop`: `n! (b / n) ^ n → ∞` for `e ≤ b`.
* `Real.sum_log_div_le`: `∑_{1 ≤ k ≤ x} log (x / k) ≤ x` for `0 ≤ x`.
-/

public section

open Nat hiding log
open Stirling Finset

/-- The logarithms of the distances from `j` to the earlier indices sum to `log (j!)`. -/
theorem Fin.sum_log_sub_eq_log_factorial {n : ℕ} (j : Fin n) :
    ∑ i ∈ Finset.Iio j, Real.log ((j : ℝ) - i) = Real.log (j.val.factorial : ℝ) := by
  have h : (∑ i ∈ Iio j, Real.log ((j : ℝ) - i)) =
      ∑ i ∈ range j.val, Real.log ((j : ℝ) - i) := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, sum_map]
    rfl
  rw [h, ← sum_range_reflect (fun i : ℕ ↦ Real.log ((j : ℝ) - i))]
  refine (sum_congr rfl fun i hi ↦ ?_).trans (Real.sum_log_add_one_eq_log_factorial j.val)
  have hi' := mem_range.mp hi
  have he : j.val - 1 - i + (i + 1) = j.val := by omega
  have he' : ((j.val - 1 - i : ℕ) : ℝ) + ((i : ℝ) + 1) = (j : ℝ) := by exact_mod_cast he
  exact congrArg Real.log (by linarith only [he'])

namespace Real

variable {x : ℝ}

/-- Bound the logarithm of a factorial from below using its last `S` factors.
When `w ≤ S` the left side vanishes by natural subtraction. -/
theorem slack_mul_log_le_log_factorial (w S : ℕ) :
    (S : ℝ) * log ((w - S + 1 : ℕ) : ℝ) ≤ log (w.factorial : ℝ) := by
  rcases le_total S w with h | h
  · have hp : (w - S + 1) ^ S ≤ w.factorial := by
      calc
        _ ≤ (w - S).factorial * (w - S + 1) ^ S :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ ≤ (w - S + S).factorial := Nat.factorial_mul_pow_le_factorial
        _ = _ := by rw [Nat.sub_add_cancel h]
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hp)
  · simpa [Nat.sub_eq_zero_of_le h] using log_natCast_nonneg w.factorial

/-- Bound the increase of `log n!` by charging every new factor at most `log n`.
For `n ≤ m` the natural subtraction vanishes, and this is monotonicity. -/
theorem log_factorial_le_add_sub_mul_log (m n : ℕ) :
    log n ! ≤ log m ! + (n - m : ℕ) * log n := by
  rcases le_or_gt n m with h | h
  · simpa [Nat.sub_eq_zero_of_le h] using
      (log_le_log (by positivity : (0 : ℝ) < n !) (by exact_mod_cast factorial_le h))
  · have he : m + (n - m) = n := Nat.add_sub_of_le h.le
    have hfac : n ! ≤ m ! * n ^ (n - m) := by
      calc
        _ = m ! * (m + 1).ascFactorial (n - m) := by rw [factorial_mul_ascFactorial, he]
        _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [he] using
            (ascFactorial_le_pow_add m (n - m)))
    have hlog := log_le_log (by positivity : (0 : ℝ) < n !)
      (by exact_mod_cast hfac : (n ! : ℝ) ≤ (m ! : ℝ) * (n : ℝ) ^ (n - m))
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt h).ne'
    rwa [log_mul (by positivity) (pow_ne_zero _ hn), log_pow] at hlog

/-- For the logarithmic cost `log(l!) + l C` with `C ≥ 0`, increasing the order by
at most `e` costs at most `e (log B + C)` when the resulting order is at most `B`. -/
theorem log_factorial_add_mul_le_of_le_add {l r e B : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hl : l ≤ r + e) (hB : l ≤ B) :
    log l ! + l * C ≤ log r ! + r * C + e * (log B + C) := by
  have he : ((l - r : ℕ) : ℝ) ≤ e := by
    exact_mod_cast Nat.sub_le_iff_le_add.mpr (by simpa [add_comm] using hl)
  have hlog : log (l : ℝ) ≤ log (B : ℝ) := by
    by_cases h : l = 0
    · simpa [h] using log_natCast_nonneg B
    · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hB)
  have hfac := (log_factorial_le_add_sub_mul_log r l).trans
    (add_le_add_right (mul_le_mul he hlog (log_natCast_nonneg _) (Nat.cast_nonneg _)) _)
  have hlin := mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (l : ℝ) ≤ (r : ℝ) + e) hC
  linarith only [hfac, hlin]

/-- The upper Stirling bound `log n! ≤ n log n - n + (1 / 2) log n + 1` for every natural number
`n`, with equality at `n = 1`. -/
theorem log_factorial_le (n : ℕ) : log n ! ≤ n * log n - n + log n / 2 + 1 := by
  obtain _ | m := n
  · simp
  have hlog := log_le_log (stirlingSeq'_pos m) (stirlingSeq'_antitone (Nat.zero_le m))
  simp (disch := positivity) only [Function.comp_apply, log_stirlingSeq_formula,
    log_mul, log_div, log_exp, factorial_one, cast_one, log_one] at hlog
  linarith

/-- The upper bound `log ⌊x⌋₊! ≤ x log x - x + (1 / 2) log x + 1` for real `x ≥ 1`; it is an
equality at `x = 1`. -/
theorem log_floor_factorial_le (hx : 1 ≤ x) :
    log ⌊x⌋₊ ! ≤ x * log x - x + log x / 2 + 1 := by
  have hn : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast one_le_floor_iff x |>.mpr hx
  set n : ℝ := (⌊x⌋₊ : ℝ)
  have hnx : n ≤ x := floor_le (by linarith)
  -- `t log t - t` increases from `n` to `x`, since `x (log x - log n) ≥ x (1 - n / x) = x - n`.
  have hlog : 1 - n / x ≤ log x - log n := by
    rw [← log_div (by linarith) (by linarith), ← inv_div]
    exact one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
  have : x * (1 - n / x) = x - n := by field_simp
  nlinarith [log_factorial_le ⌊x⌋₊, log_nonneg hn, log_le_log (by linarith) hnx,
    mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ x)]

/-- The lower bound `x log x - x - (1 / 2) log x + (1 / 2) log π ≤ log ⌊x⌋₊!` for real `x ≥ 1`. -/
theorem le_log_floor_factorial (hx : 1 ≤ x) :
    x * log x - x - log x / 2 + log π / 2 ≤ log ⌊x⌋₊ ! := by
  have hn₀ : ⌊x⌋₊ ≠ 0 := one_le_iff_ne_zero.mp <| one_le_floor_iff x |>.mpr hx
  have hn : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast one_le_floor_iff x |>.mpr hx
  set n : ℝ := (⌊x⌋₊ : ℝ)
  have _ : n ≤ x := floor_le (by linarith)
  have hxn : x < n + 1 := lt_floor_add_one x
  -- The increment of `t log t - t` from `n` to `x` is at most `(x - n) log x ≤ log x`, since
  -- `n (log x - log n) ≤ n (x / n - 1) = x - n`.
  have hlog : log x - log n ≤ x / n - 1 := by
    rw [← log_div (by linarith) (by linarith)]
    exact log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have : n * (x / n - 1) = x - n := by field_simp
  -- `x < n + 1 ≤ 2 n`, so `log x ≤ log 2 + log n`.
  have hx2 : log x ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  have hst := le_log_factorial_stirling hn₀
  rw [log_mul two_ne_zero pi_ne_zero] at hst
  nlinarith [log_nonneg hx, mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ n)]

/-- The two-sided estimate `|log ⌊x⌋₊! - (x log x - x)| ≤ (1 / 2) log x + 1` for real `x ≥ 1`. -/
theorem abs_log_floor_factorial_sub_le (hx : 1 ≤ x) :
    |log ⌊x⌋₊ ! - (x * log x - x)| ≤ log x / 2 + 1 := by
  have := log_floor_factorial_le hx
  have := le_log_floor_factorial hx
  have := log_nonneg (by linarith [two_le_pi] : 1 ≤ π)
  rw [abs_le]
  constructor <;> linarith

/-- `∑_{1 ≤ k ≤ x} log (x / k) ≤ x` for real `x ≥ 0`: the sum is `log (x ^ n / n!)` with
`n = ⌊x⌋₊`, and `x ^ n / n! ≤ e ^ x`. -/
theorem sum_log_div_le (hx : 0 ≤ x) : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, log (x / k) ≤ x := by
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
  · simpa [h] using hx
  have hx1 : 0 < x := Nat.floor_pos.mp h |>.trans_lt' one_pos
  have hprod : ∏ k ∈ Finset.Icc 1 ⌊x⌋₊, (x / k) = x ^ ⌊x⌋₊ / (⌊x⌋₊ ! : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right,
      ← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod, Finset.Ico_add_one_right_eq_Icc]
  rw [← log_prod fun k hk ↦ (div_pos hx1 (by
    exact_mod_cast (Finset.mem_Icc.mp hk).1)).ne', hprod]
  exact (log_le_iff_le_exp (by positivity)).mpr (pow_div_factorial_le_exp x hx _)

end Real

namespace Stirling

open Real in
/-- A lower bound for the squared factorial, valid for every natural `m`:
`((m + 1/2) / e) ^ (2 m + 1) ≤ (m!) ^ 2`. -/
theorem add_half_div_exp_one_pow_le_factorial_sq (m : ℕ) :
    ((m + 1 / 2) / exp 1) ^ (2 * m + 1) ≤ (m ! : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h : (1 / 2 : ℝ) / exp 1 ≤ 1 :=
      (div_le_one (exp_pos 1)).2 (by linarith [one_le_exp zero_le_one])
    simpa using h
  have hm' : (1 : ℝ) ≤ m := mod_cast Nat.one_le_iff_ne_zero.2 hm
  -- `(1 + 1 / (2 m)) ^ (2 m) ≤ e` replaces `m + 1/2` by `m` in the base.
  have hbase : ((m : ℝ) + 1 / 2) ^ (2 * m) ≤ m ^ (2 * m) * exp 1 := by
    have h : (m : ℝ) + 1 / 2 ≤ m * exp (1 / (2 * m)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (1 / (2 * m : ℝ))) m.cast_nonneg
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    calc ((m : ℝ) + 1 / 2) ^ (2 * m) ≤ (m * exp (1 / (2 * m))) ^ (2 * m) := by gcongr
      _ = m ^ (2 * m) * exp 1 := by
        rw [mul_pow, ← exp_natCast_mul]
        congr 2
        push_cast
        field_simp
  calc ((m + 1 / 2) / exp 1) ^ (2 * m + 1)
      = ((m : ℝ) + 1 / 2) ^ (2 * m) * (m + 1 / 2) / exp 1 ^ (2 * m + 1) := by
        rw [div_pow, pow_succ ((m : ℝ) + 1 / 2)]
    _ ≤ m ^ (2 * m) * exp 1 * (2 * π * m) / exp 1 ^ (2 * m + 1) := by
        gcongr
        nlinarith [two_le_pi]
    _ = (√(2 * π * m) * (m / exp 1) ^ m) ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity), div_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ,
          mul_comm m 2]
        field_simp
    _ ≤ (m ! : ℝ) ^ 2 := by
        gcongr
        exact le_factorial_stirling m

end Stirling

namespace TauCeti

open Filter

open Real in
/-- The upper Stirling bound `n! ≤ e √n (n / e) ^ n` for `n ≠ 0`, with equality at `n = 1`. -/
theorem factorial_le_exp_one_mul_sqrt_mul_pow {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ exp 1 * √n * (n / exp 1) ^ n := by
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul, log_div, log_exp, Real.log_pow, log_sqrt]
  linarith [log_factorial_le n]

/-- For `0 < d < e`, eventually `(n + 1)! d ^ (n + 1) ≤ (n + 1) ^ (n + 1)`. -/
theorem eventually_factorial_succ_mul_pow_le {d : ℝ} (hd : 0 < d) (hde : d < Real.exp 1) :
    ∀ᶠ n : ℕ in atTop, ((n + 1)! : ℝ) * d ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  have hlogd : Real.log d < 1 := (Real.log_lt_iff_lt_exp hd).2 hde
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x / 2 / x + 1 / x) atTop (nhds 0) := by
    simpa [div_right_comm] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).div_const 2).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [((hlim.comp hnat).eventually (gt_mem_nhds (sub_pos.2 hlogd)))] with n hn
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  have herr : Real.log ((n : ℝ) + 1) / 2 + 1 < ((n : ℝ) + 1) * (1 - Real.log d) := by
    simp only [Function.comp_apply] at hn
    rw [← add_div, div_lt_iff₀ hnpos] at hn
    linarith only [hn]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hfac := Real.log_factorial_le (n + 1)
  push_cast at hfac ⊢
  linarith only [hfac, herr]

/-- For `e ≤ b`, the quantity `n! (b / n) ^ n` tends to infinity with `n`: by Stirling's lower bound
it is at least `√(2πn)`. For `0 ≤ b < e` it tends to `0` instead. -/
theorem tendsto_factorial_mul_div_pow_atTop {b : ℝ} (hb : Real.exp 1 ≤ b) :
    Tendsto (fun n : ℕ ↦ (n ! : ℝ) * (b / n) ^ n) atTop atTop := by
  have hb0 : 0 < b := (Real.exp_pos 1).trans_le hb
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc √(2 * Real.pi * n) ≤ √(2 * Real.pi * n) * (b / Real.exp 1) ^ n :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _)
          (one_le_pow₀ ((one_le_div (Real.exp_pos 1)).2 hb))
    _ = √(2 * Real.pi * n) * (n / Real.exp 1) ^ n * (b / n) ^ n := by
        rw [mul_assoc (√_), ← mul_pow]
        field_simp
    _ ≤ n ! * (b / n) ^ n := by
        gcongr
        exact le_factorial_stirling n

end TauCeti
