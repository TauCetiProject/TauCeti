/-
Copyright (c) 2026 Matteo Cipollina, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Algebra.Order.Field.GeomSum
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Elementary bounds for the real logarithm

From `log x ≤ x - 1` for `x > 0` (`Real.log_le_sub_one_of_pos`) applied at `x = 2`, `x / 2`, and
`η * x`, one obtains `log 4 = 2 log 2 ≤ 2`, `log x / x ≤ 1 / 2` for every real `x ≥ 0` (holding at
`x = 0` via `0 / 0 = 0`), and the scaled tangent-line bound `log x ≤ η * x - log η - 1` for every
`x > 0` and slope `η > 0`. The first compares explicit prime-counting constants involving `log 4`
with rational constants, the second bounds the contribution `log p / p` of a single prime at a
real cutoff `x` when passing between inclusive and strict prime sums, and the third bounds
logarithmic growth linearly with arbitrarily small slope `η`. Against a power instead,
Mathlib's `log x ≤ x ^ ε / ε` gives `ε log x · x ^ (-ε) ≤ 1` for `x ≥ 0` and every real `ε`
(`Real.mul_log_mul_rpow_neg_le_one`), which turns a bound `≫ 1 / log q` into the power form
`≫ ε q ^ (-ε)` with a constant independent of `ε`. Conversely, `e < 3` yields
`1 < log x` for every `x ≥ 3` (`Real.one_lt_log_of_three_le`), and `1 ≤ log (e N / s)` for
`0 < s ≤ N` (`Real.one_le_log_exp_one_mul_div`), the logarithmic factor of sparse-recovery
sample sizes. From `e² < (3 / 2) ^ 5`
(Mathlib's `Real.exp_one_lt_d9`) one obtains `log (3 / 2) > 2 / 5`
(`Real.two_fifths_lt_log_three_halves`), which locates the zero of the unoffset logarithmic
integral below `3 / 2`.

This file also records the explicit decimal lower bounds `0.4054 < log (3 / 2)`,
`1.9365 < log 7`, `2.302585 < log 10` and `5.3459 < log 210`, and the numerical enclosure
`-0.366513 ≤ log (log 2) ≤ -0.366512` for the iterated logarithm at `2`, used in
logarithmic-integral estimates. The enclosure `2.77 < 3 log₁₂ 10 < 2.78` locates the
matrix multiplication exponent bound of Bini, Capovani, Lotti and Romani.

Near `1` from below, `|log x| ≤ 2 (1 - x)` for `1 / 2 ≤ x ≤ 1`
(`Real.abs_log_le_two_mul_one_sub`), which turns exponential decay of `1 - x` into exponential
decay of `log x`, as for the modulus `|α|²` of a section tending to one. For every `x ≤ 1` the
truncation `min (-log x) 1` obeys the same bound (`Real.min_neg_log_one_le_two_mul_one_sub`),
which compares the truncated logarithm of `|α|²` with the defect `1 - |α|²`.
A lower bound `κ` on a power `x ^ m` gives `1 - x ≤ -log κ / m` for `x ≥ 0`
(`Real.one_sub_le_neg_log_div_of_le_pow`).

Raising Mathlib's `|log x| x ^ t < 1 / t` on `(0, 1]` to the power `1 / θ` with `t = p θ`
dominates a power by a negative power of the logarithm near `0`:
`x ^ p ≤ (p θ) ^ (-1/θ) |log x| ^ (-1/θ)` for `|x| < 1` (`Real.rpow_le_mul_abs_log_rpow`), so a
Hölder modulus of continuity is a logarithmic modulus of every order.

`Real.neg_log_le_sqrt_two_div` bounds `-log x` by `sqrt (2 / x)` for every `x ≥ 0`,
including the totalized value at zero. `Real.posLog_le_sqrt_two_mul_abs` bounds
`posLog x` by `sqrt (2 * |x|)` for every real `x`.
Applied to reciprocal distances, these inequalities dominate logarithmic singularities by
inverse-square-root kernels. Their integrals control dyadic averages and the choice of circles
in Hadamard minimum-modulus estimates.

`Real.sq_log_mul_exp_one_le_sixteen_mul_sqrt` squares `e y ≤ exp y` (`Real.exp_one_mul_le_exp`)
at `y = log x / 4`: since `L² e^{−L/2}` peaks at `L = 4` with value `16 / e²`, the square of the
logarithm is at most `16 √x / e²` for `x ≥ 1`. This bounds the prime powers that are not primes
in explicit prime-counting estimates.

In the other direction, a small logarithm bounds a power from above: if `log z ≤ L` and
`n L ≤ ε` with `0 ≤ ε ≤ 1 / 2`, then `z^n ≤ 1 + 2 ε` for every real `z`
(`TauCeti.pow_le_one_add_two_mul_of_log_le`), since `z^n ≤ |z^n| ≤ exp (n log z)`
(`Real.abs_rpow_le_exp_log_mul`) and `exp ε ≤ 1 / (1 - ε) ≤ 1 + 2 ε`. This bounds the powers
`ζ(s)^n` of a zeta function whose logarithm is bounded by an exponentially decaying function of
`s`.

At the stretched-exponential scale `a = x · exp (x ^ ε)`, the logarithm `log (2 a)` is
`log 2 + log x + x ^ ε`, and each term is at most `x ^ (1 + ε)` for `x ≥ 1` and `ε ≥ 0`, so
`log (2 a) ≤ 3 x ^ (1 + ε)` (`Real.log_two_mul_mul_exp_rpow_le`).

In base two, the concave function `t ↦ logb 2 (1 + t)` lies above its chord from `(0, 0)` to
`(1, 1)` and is at least `1` for `t ≥ 1`, so `min 1 t ≤ logb 2 (1 + t)` for every `t ≥ 0`
(`Real.min_one_le_logb_two_one_add`). Both sides agree at `t = 1`, so the bound fails for every
base above `2`. It pays for the new edges when two fibres merge in the edge-isoperimetric
inequality on the Boolean cube.

For `x ≥ 0`, `log (1 + x)` lies below its cubic Taylor polynomial `x - x² / 2 + x³ / 3`
(`Real.log_one_add_le_cubic`): the difference vanishes at `0` and has derivative
`x³ / (1 + x) ≥ 0`. It turns the rate `x - log (1 + x)` of the upper chi-squared tail into the
polynomial rate `x² / 2 - x³ / 3`.

## Main results

* `Real.abs_two_mul_log_one_add_div_two_sub_le` bounds the quadratic approximation error
  of `2 log (1 + w / 2)` by `δ w²` for `|w| ≤ δ ≤ 1`.

* `Real.log_two_le_one`: `log 2 ≤ 1`.
* `Real.one_lt_log_of_three_le`: `1 < log x` for `3 ≤ x`.
* `Real.one_le_log_exp_one_mul_div`: `1 ≤ log (e N / s)` for `0 < s ≤ N`.
* `Real.log_four_le_two`: `log 4 ≤ 2`.
* `Real.two_fifths_lt_log_three_halves`: `2 / 5 < log (3 / 2)`.
* `Real.log_div_self_le_half`: `log x / x ≤ 1 / 2` for every nonnegative real `x`.
* `Real.log_le_mul_sub_log_sub_one`: `log x ≤ η * x - log η - 1` for `x > 0` and `η > 0`.
* `Real.mul_log_mul_rpow_neg_le_one`: `ε log x · x ^ (-ε) ≤ 1` for `x ≥ 0` and every real `ε`.
* `Real.log_one_add_le_cubic`: `log (1 + x) ≤ x - x² / 2 + x³ / 3` for `x ≥ 0`.
* `TauCeti.lt_log_three_halves`: `0.4054 < log (3 / 2)`.
* `TauCeti.lt_log_seven` and `TauCeti.lt_log_ten`: `1.9365 < log 7` and `2.302585 < log 10`.
* `TauCeti.lt_log_two_hundred_ten`: `5.3459 < log 210`.
* `TauCeti.le_log_log_two` and `TauCeti.log_log_two_le`: `-0.366513 ≤ log (log 2) ≤ -0.366512`.
* `TauCeti.lt_three_mul_logb_twelve_ten` and `TauCeti.three_mul_logb_twelve_ten_lt`:
  `2.77 < 3 log₁₂ 10 < 2.78`.
* `Real.abs_log_le_two_mul_one_sub`: `|log x| ≤ 2 (1 - x)` for `1 / 2 ≤ x ≤ 1`.
* `Real.abs_log_le_inv_mul_rpow_add_rpow`: `|log x| ≤ δ⁻¹ (x ^ (-δ) + x ^ δ)` for `x ≥ 0` and
  `δ > 0`.
* `Real.rpow_le_mul_abs_log_rpow`: `x ^ p ≤ (p θ) ^ (-θ⁻¹) |log x| ^ (-θ⁻¹)` for `|x| < 1`,
  `p > 0` and `θ ≥ 0`.
* `Real.min_neg_log_one_le_two_mul_one_sub`: `min (-log x) 1 ≤ 2 (1 - x)` for `x ≤ 1`.
* `Real.neg_log_le_sqrt_two_div`: `-log x ≤ sqrt (2 / x)` for every nonnegative real `x`.
* `Real.posLog_le_sqrt_two_mul_abs`: `posLog x ≤ sqrt (2 * |x|)` for every real `x`.
* `Real.sq_log_mul_exp_one_le_sixteen_mul_sqrt`: `(log x · e)² ≤ 16 √x` for `x ≥ 1`.
* `Real.mul_log_natCast_div_le_log_of_pow_le_mul_pow`: a logarithmic bound from a
  cross-multiplied comparison of natural powers.
* `Real.log_natCast_le_three_mul_log_div_two`: `log n ≤ 3 log ⌊n / 2⌋` for a natural number
  `n ≥ 4`.
* `TauCeti.pow_le_one_add_two_mul_of_log_le`: `z^n ≤ 1 + 2 ε` when `log z ≤ L`, `n L ≤ ε` and
  `0 ≤ ε ≤ 1 / 2`.
* `Real.log_sub_one_div_le_log`: `log a - 1 / m ≤ log m` for `0 ≤ m` and `0 ≤ a ≤ m + 1`.
* `TauCeti.pow_le_of_mul_log_le_log`: a natural power bound from a logarithmic comparison.
* `TauCeti.log_add_sub_log_le_log_one_add`: `log (T + r) - log T ≤ log (1 + r)` for `T ≥ 1` and
  `r ≥ 0`.
* `TauCeti.log_add_sub_log_le_two_mul_log`: `log (T + r) - log T ≤ 2 log r` for `T ≥ 1` and
  `log r ≥ 1`.
* `Real.log_two_mul_mul_exp_rpow_le`: `log (2 x exp (x ^ ε)) ≤ 3 x ^ (1 + ε)` for `x ≥ 1` and
  `ε ≥ 0`.
* `Real.min_one_le_logb_two_one_add`: `min 1 t ≤ logb 2 (1 + t)` for `t ≥ 0`.
* `Real.neg_two_le_mul_log_one_add_div`: `-2 ≤ t * log (1 + (z - 1) / t)` for `0 ≤ z` and
  `2 ≤ t`.
* `Real.geom_sum_le_pow_div_log`: `∑_{j < J} x ^ j ≤ x ^ J / log x` for `x > 1`.
-/

public section

namespace Real

/-- The natural logarithm of `2` is at most `1`. -/
theorem log_two_le_one : log 2 ≤ 1 :=
  (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)

/-- For `x ≥ 3`, `1 < log x`. -/
theorem one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < log x :=
  (lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hx)

/-- For `0 < s ≤ N`, `1 ≤ log (e N / s)`. -/
theorem one_le_log_exp_one_mul_div {s N : ℝ} (hs : 0 < s) (hsN : s ≤ N) :
    1 ≤ log (exp 1 * N / s) := by
  have hN := hs.trans_le hsN
  rw [le_log_iff_exp_le (by positivity), mul_div_assoc]
  exact le_mul_of_one_le_right (exp_pos 1).le ((one_le_div hs).2 hsN)

/-- For natural numbers `s ≤ p`, `log (e p / s)` is nonnegative even when `s = 0`. -/
theorem log_exp_one_mul_div_nonneg {p s : ℕ} (hsp : s ≤ p) :
    0 ≤ log (exp 1 * p / s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
  exact zero_le_one.trans (one_le_log_exp_one_mul_div (by exact_mod_cast hs) hsp')

/-- For `s ≤ p` and `r = min (a s) p`, `r log (e p / r) ≤ a s log (e p / s)`: the sample size
condition at order `r` follows from the one at order `s`. -/
theorem min_mul_log_exp_one_mul_div_le {a p s : ℕ} (hsp : s ≤ p) :
    (min (a * s) p : ℕ) * log (exp 1 * p / (min (a * s) p : ℕ)) ≤
      a * (s * log (exp 1 * p / s)) := by
  rcases Nat.eq_zero_or_pos (a * s) with h0 | h0
  · rcases Nat.mul_eq_zero.1 h0 with rfl | rfl <;> simp
  obtain ⟨ha, hs⟩ := CanonicallyOrderedAdd.mul_pos.1 h0
  set r := min (a * s) p
  have hsr : s ≤ r := le_min (Nat.le_mul_of_pos_left s ha) hsp
  have : (0 : ℝ) < s := by exact_mod_cast hs
  have hr : (0 : ℝ) < r := by exact_mod_cast hs.trans_le hsr
  have hp : (0 : ℝ) < p := by exact_mod_cast hs.trans_le hsp
  have hlog := log_exp_one_mul_div_nonneg (min_le_right (a * s) p)
  rw [← mul_assoc]
  gcongr
  exact_mod_cast min_le_left (a * s) p

/-- The natural logarithm of `4` is at most `2`. -/
theorem log_four_le_two : log 4 ≤ 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, log_pow]
  norm_num
  linarith [log_two_le_one]

/-- `2 / 5 < log (3 / 2)`, from `e² < (3 / 2) ^ 5` and `e < 2.7182818286`. -/
theorem two_fifths_lt_log_three_halves : (2 / 5 : ℝ) < log (3 / 2) := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  refine (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
  rw [← exp_natCast_mul, show ((5 : ℕ) : ℝ) * (2 / 5) = (2 : ℕ) * 1 by norm_num, exp_natCast_mul]
  have h := exp_one_lt_d9
  have h0 := (exp_pos 1).le
  nlinarith

/-- For every nonnegative real `x`, `log x / x ≤ 1 / 2` (holding at `x = 0` via `0 / 0 = 0`). -/
theorem log_div_self_le_half {x : ℝ} (hx : 0 ≤ x) : log x / x ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num
  have h := log_le_sub_one_of_pos (half_pos hx)
  rw [log_div hx.ne' two_ne_zero] at h
  rw [div_le_iff₀ hx]
  linarith [log_le_sub_one_of_pos zero_lt_two]

/-- For `x > 0` and any positive slope `η > 0`, `log x ≤ η * x - log η - 1`. This is the
tangent-line inequality `log (η * x) ≤ η * x - 1` rearranged for `log x`. -/
theorem log_le_mul_sub_log_sub_one {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    log x ≤ η * x - log η - 1 := by
  have h := log_le_sub_one_of_pos (mul_pos hη hx)
  rw [log_mul hη.ne' hx.ne'] at h
  linarith

/-- For `x ≥ 0` and every real `ε`, `ε log x · x ^ (-ε) ≤ 1`. For `ε > 0` this is
`log x ≤ x ^ ε / ε` (`Real.log_le_rpow_div`) multiplied by `ε x ^ (-ε)`; the case `ε < 0` is the
case `-ε` at `x⁻¹`, and at `ε = 0` the left side vanishes. -/
theorem mul_log_mul_rpow_neg_le_one (ε : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ε * log x * x ^ (-ε) ≤ 1 := by
  have key {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ) : δ * log y * y ^ (-δ) ≤ 1 := by
    rcases hy.eq_or_lt with rfl | hy
    · simp
    have := (le_div_iff₀ hδ).mp (log_le_rpow_div hy.le hδ)
    rw [rpow_neg hy.le, ← div_eq_mul_inv, div_le_one (rpow_pos_of_pos hy _)]
    linarith
  rcases lt_trichotomy ε 0 with hε | rfl | hε
  · have := key (inv_nonneg.mpr hx) (neg_pos.mpr hε)
    rwa [log_inv, neg_neg, inv_rpow hx, ← rpow_neg hx, neg_mul_neg] at this
  · simp
  · exact key hx hε

/-- For `x ≥ 0`, `log (1 + x)` is at most its cubic Taylor polynomial `x - x² / 2 + x³ / 3`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  -- The difference vanishes at `0` and has derivative `t ^ 3 / (1 + t) ≥ 0` for `t ≥ 0`.
  have hmono : MonotoneOn (fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - log (1 + t)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ t ^ 3 / (1 + t)) (convex_Ici 0)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have : 1 + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
      fun_prop (disch := assumption)
    · rw [interior_Ici] at ht
      have h1 : 0 < 1 + t := by linarith [Set.mem_Ioi.1 ht]
      have hd := ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)).fun_sub (((hasDerivAt_id' t).const_add 1).log h1.ne'))
      convert hd.hasDerivWithinAt using 1
      field_simp
      push_cast
      ring
    · rw [interior_Ici] at ht
      have := Set.mem_Ioi.1 ht
      positivity
  have := hmono Set.self_mem_Ici hx hx
  norm_num at this
  linarith

/-- Near `1` from below the logarithm is controlled by the distance to `1`: for `1 / 2 ≤ x ≤ 1`,
`|log x| ≤ 2 (1 - x)`. -/
theorem abs_log_le_two_mul_one_sub {x : ℝ} (hx : 1 / 2 ≤ x) (hx₁ : x ≤ 1) :
    |log x| ≤ 2 * (1 - x) := by
  have hx₀ : 0 < x := by linarith
  -- `-log x = log x⁻¹ ≤ x⁻¹ - 1 = (1 - x) / x ≤ 2 (1 - x)`.
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [log_inv, inv_eq_one_div, div_sub_one hx₀.ne', le_div_iff₀ hx₀] at h
  rw [abs_of_nonpos (log_nonpos hx₀.le hx₁)]
  nlinarith

/-- Two-sided power bound for the logarithm: `|log x| ≤ δ⁻¹ (x ^ (-δ) + x ^ δ)` for `x ≥ 0` and
`δ > 0`. -/
theorem abs_log_le_inv_mul_rpow_add_rpow {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    |log x| ≤ δ⁻¹ * (x ^ (-δ) + x ^ δ) := by
  have h₁ := log_le_rpow_div hx hδ
  have h₂ := neg_rpow_div_le_log hx hδ
  have h₃ : 0 ≤ x ^ (-δ) / δ := by positivity
  have h₄ : 0 ≤ x ^ δ / δ := by positivity
  rw [neg_div] at h₂
  rw [← div_eq_inv_mul, add_div, abs_le]
  constructor <;> linarith

/-- A power is dominated by a negative power of the logarithm near `0`: for `|x| < 1`, `p > 0` and
`θ ≥ 0`, `x^p ≤ (p θ)^{−1/θ} |log x|^{−1/θ}`, from `|log x| |x|^{pθ} < 1/(pθ)`. -/
theorem rpow_le_mul_abs_log_rpow {x p θ : ℝ} (hx : |x| < 1) (hp : 0 < p) (hθ : 0 ≤ θ) :
    x ^ p ≤ (p * θ) ^ (-θ⁻¹) * |log x| ^ (-θ⁻¹) := by
  refine (le_abs_self _).trans <| (abs_rpow_le_abs_rpow x p).trans ?_
  rcases hθ.eq_or_lt with rfl | hθ
  · simpa using rpow_le_one (abs_nonneg x) hx.le hp.le
  rcases (abs_nonneg x).eq_or_lt with h0 | hx0
  · rw [← h0, zero_rpow hp.ne']
    positivity
  have ht : 0 < p * θ := by positivity
  have hlog : 0 < |log x| := by
    rw [← log_abs]
    exact abs_pos.2 (log_neg hx0 hx).ne
  have h := abs_log_mul_self_rpow_lt |x| (p * θ) hx0 hx.le ht
  rw [log_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hx0 _)] at h
  -- Raise `|log x| |x|^{pθ} ≤ (pθ)⁻¹` to the power `1/θ`.
  have h' : |log x| ^ θ⁻¹ * |x| ^ p ≤ (p * θ) ^ (-θ⁻¹) := by
    calc |log x| ^ θ⁻¹ * |x| ^ p = (|log x| * |x| ^ (p * θ)) ^ θ⁻¹ := by
          rw [mul_rpow hlog.le (by positivity), ← rpow_mul hx0.le,
            mul_inv_cancel_right₀ hθ.ne']
      _ ≤ (p * θ)⁻¹ ^ θ⁻¹ := by
          gcongr
          simpa using h.le
      _ = (p * θ) ^ (-θ⁻¹) := by rw [inv_rpow ht.le, rpow_neg ht.le]
  calc |x| ^ p = |log x| ^ (-θ⁻¹) * (|log x| ^ θ⁻¹ * |x| ^ p) := by
        rw [← mul_assoc, ← rpow_add hlog, neg_add_cancel, rpow_zero, one_mul]
    _ ≤ |log x| ^ (-θ⁻¹) * (p * θ) ^ (-θ⁻¹) := by gcongr
    _ = _ := mul_comm _ _

/-- For every `x ≤ 1`, the truncation of `-log x` at height one is controlled by the distance
to `1`: `min (-log x) 1 ≤ 2 (1 - x)`. For `x ≤ 0` the right side is at least `2`. -/
theorem min_neg_log_one_le_two_mul_one_sub {x : ℝ} (hx₁ : x ≤ 1) :
    min (-log x) 1 ≤ 2 * (1 - x) := by
  rcases le_or_gt x 0 with hx | hx
  · linarith [min_le_right (-log x) 1]
  -- `1 - log x ≤ exp (-log x) = x⁻¹`, so `x (1 - log x) ≤ 1`.
  have hexp : x * (-log x + 1) ≤ 1 := by
    have h := add_one_le_exp (-log x)
    rw [exp_neg, exp_log hx] at h
    calc x * (-log x + 1) ≤ x * x⁻¹ := mul_le_mul_of_nonneg_left h hx.le
      _ = 1 := mul_inv_cancel₀ hx.ne'
  rcases le_total (-log x) 1 with h | h
  · -- `(1 - x) (1 - log x) ≥ -log x` and `1 - log x ≤ 2`.
    rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left (show -log x + 1 ≤ 2 by linarith)
      (sub_nonneg.2 hx₁)]
  · rw [min_eq_right h]
    nlinarith

/-- If a power `x ^ m`, `m ≠ 0`, of a nonnegative `x` is at least `κ > 0`, then `x` is not far below
`1`: `1 - x ≤ -log κ / m`. There is no upper bound on `x` or `κ`. -/
theorem one_sub_le_neg_log_div_of_le_pow {x κ : ℝ} {m : ℕ} (hx : 0 ≤ x) (hκ : 0 < κ) (hm : m ≠ 0)
    (h : κ ≤ x ^ m) : 1 - x ≤ -log κ / m := by
  have hx0 : 0 < x := hx.lt_of_ne fun h0 ↦ by simp [← h0, hm, hκ.not_ge] at h
  have hlog : log κ ≤ m * log x := by simpa [log_pow] using log_le_log hκ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [log_le_sub_one_of_pos hx0, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The negative logarithm is bounded by an inverse-square-root majorant on the nonnegative
half-line, including its totalized value at zero. -/
theorem neg_log_le_sqrt_two_div {x : ℝ} (hx : 0 ≤ x) :
    -Real.log x ≤ Real.sqrt (2 / x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  by_cases ht : 0 ≤ -Real.log x
  · have hmain : (-Real.log x) ^ 2 / 2 ≤ Real.exp (-Real.log x) := by
      simpa using Real.pow_div_factorial_le_exp (-Real.log x) ht 2
    have hexp : Real.exp (-Real.log x) = x⁻¹ := by
      simp [Real.exp_neg, Real.exp_log hx]
    have hsq : (-Real.log x) ^ 2 ≤ 2 / x := by
      rw [hexp] at hmain
      rw [div_eq_mul_inv]
      nlinarith [hmain]
    exact (Real.le_sqrt ht (div_nonneg (by norm_num) hx.le)).2 hsq
  · exact (lt_of_not_ge ht).le.trans (Real.sqrt_nonneg _)

/-- The positive logarithm is bounded by a square-root majorant, including zero. -/
theorem posLog_le_sqrt_two_mul_abs (x : ℝ) : Real.posLog x ≤ Real.sqrt (2 * |x|) := by
  rw [Real.posLog_apply]
  refine max_le (Real.sqrt_nonneg _) ?_
  simpa only [Real.log_inv, neg_neg, div_inv_eq_mul, Real.log_abs] using
    (neg_log_le_sqrt_two_div (inv_nonneg.mpr (abs_nonneg x)))

/-- For `x ≥ 1`, `(log x · e)² ≤ 16 √x`: the maximum of `L² e^{−L/2}` is `16/e²`, at `L = 4`. -/
theorem sq_log_mul_exp_one_le_sixteen_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (log x * exp 1) ^ 2 ≤ 16 * √x := by
  have hsqrt : √x = exp (log x / 4) ^ 2 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← pow_add, ← exp_natCast_mul,
      show ((2 + 2 : ℕ) : ℝ) * (log x / 4) = log x by push_cast; ring, exp_log (by linarith)]
  have h := pow_le_pow_left₀ (by have := log_nonneg hx; positivity)
    (exp_one_mul_le_exp (x := log x / 4)) 2
  rw [hsqrt]
  nlinarith

/-- For a natural number `n ≥ 4`, halving `n` keeps at least a third of its logarithm:
`log n ≤ 3 log ⌊n / 2⌋`. This fails for `n = 2` and `n = 3`, where the right side is `0`. -/
theorem log_natCast_le_three_mul_log_div_two {n : ℕ} (hn : 4 ≤ n) :
    log n ≤ 3 * log (n / 2 : ℕ) := by
  have hm : 2 ≤ n / 2 := by omega
  have h : n ≤ (n / 2) ^ 3 := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    nlinarith [Nat.mul_le_mul hm hm]
  calc log n ≤ log (((n / 2 : ℕ) : ℝ) ^ 3) :=
        log_le_log (by positivity) (mod_cast h)
    _ = 3 * log (n / 2 : ℕ) := by simp [log_pow]

/-- An upper bound on a power of a ratio of natural numbers gives a logarithmic bound
with any nonnegative coefficient at most the exponent, including when the ratio is zero. -/
theorem mul_log_natCast_div_le_log_of_pow_le_mul_pow {p q m N : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (ham : a ≤ m) (hpow : p ^ m ≤ N * q ^ m) :
    a * log ((p : ℝ) / q) ≤ log N := by
  by_cases hq : q = 0
  · simpa [hq] using log_natCast_nonneg N
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  by_cases h : 1 ≤ (p : ℝ) / q
  · have hratio : ((p : ℝ) / q) ^ m ≤ N := by
      rw [div_pow, div_le_iff₀ (pow_pos hq' _)]
      exact_mod_cast hpow
    calc
      _ ≤ (m : ℝ) * log ((p : ℝ) / q) := mul_le_mul_of_nonneg_right ham (log_nonneg h)
      _ = log (((p : ℝ) / q) ^ m) := (log_pow _ _).symm
      _ ≤ _ := log_le_log (pow_pos (zero_lt_one.trans_le h) _) hratio
  · exact (mul_nonpos_of_nonneg_of_nonpos ha
      (log_nonpos (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)) (le_of_not_ge h))).trans
      (log_natCast_nonneg N)

/-- The logarithm grows by at most `1 / m` over a step of length one: for `0 ≤ m` and
`0 ≤ a ≤ m + 1`, `log a - 1 / m ≤ log m`. At `m = 0` this reads `log a ≤ 0`. -/
theorem log_sub_one_div_le_log {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (h : a ≤ m + 1) :
    log a - 1 / m ≤ log m := by
  rcases hm.eq_or_lt with rfl | hm
  · simpa using log_nonpos ha (by linarith)
  rcases ha.eq_or_lt with rfl | ha
  · have h1 := one_sub_inv_le_log_of_pos hm
    rw [log_zero, one_div]
    linarith [inv_pos.2 hm]
  have h1 := log_le_sub_one_of_pos (div_pos ha hm)
  rw [log_div ha.ne' hm.ne'] at h1
  have h2 : a / m - 1 ≤ 1 / m := by
    rw [div_sub_one hm.ne', div_le_div_iff_of_pos_right hm]
    linarith
  linarith

/-- At the stretched-exponential scale `x * exp (x ^ ε)`, for `1 ≤ x` and `0 ≤ ε`, the logarithm of
twice the scale is at most `3 * x ^ (1 + ε)`: each of `log 2`, `log x` and `x ^ ε` is at most
`x ^ (1 + ε)`. -/
theorem log_two_mul_mul_exp_rpow_le {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 ≤ x) :
    log (2 * (x * exp (x ^ ε))) ≤ 3 * x ^ (1 + ε) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy := one_le_rpow hx hε
  rw [log_mul two_ne_zero (by positivity), log_mul hx₀.ne' (exp_pos _).ne', log_exp,
    rpow_add hx₀, rpow_one]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    log_le_sub_one_of_pos hx₀,
    le_mul_of_one_le_right (zero_le_one.trans hx) hy,
    le_mul_of_one_le_left (zero_le_one.trans hy) hx,
    one_le_mul_of_one_le_of_one_le hx hy]

/-- The chord bound `min 1 t ≤ logb 2 (1 + t)` for `0 ≤ t`: on `[0, 1]` the concave function
`t ↦ logb 2 (1 + t)` lies above its chord from `(0, 0)` to `(1, 1)`, and it is at least `1` for
`t ≥ 1`. -/
theorem min_one_le_logb_two_one_add {t : ℝ} (ht : 0 ≤ t) : min 1 t ≤ logb 2 (1 + t) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h, logb, le_div_iff₀ (log_pos one_lt_two)]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos)
      (sub_nonneg.2 h) ht (sub_add_cancel 1 t)
    simp only [log_one, smul_eq_mul, mul_zero, zero_add, mul_one] at this
    convert this using 2
    ring
  · rw [min_eq_left h]
    exact (logb_self_eq_one one_lt_two).symm.le.trans
      (logb_le_logb_of_le one_lt_two two_pos (by linarith))

/-- For `0 ≤ z` and `2 ≤ t`, the quantity `t * log (1 + (z - 1) / t)` is at least `-2`. -/
theorem neg_two_le_mul_log_one_add_div {z t : ℝ} (hz : 0 ≤ z) (ht : 2 ≤ t) :
    -2 ≤ t * log (1 + (z - 1) / t) := by
  have ht0 : 0 < t := by linarith
  have h1 : -1 / t ≤ (z - 1) / t := div_le_div_of_nonneg_right (by linarith) ht0.le
  have h2 : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le two_pos ht
  have hy : 1 / 2 ≤ 1 + (z - 1) / t := by linarith [neg_div t (1 : ℝ)]
  have hty : t * ((1 + (z - 1) / t) - 1) = z - 1 := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ ht0.ne']
  set y := 1 + (z - 1) / t
  have hy0 : 0 < y := by linarith
  have hlog := one_sub_inv_le_log_of_pos hy0
  have hkey : t * (1 - y⁻¹) = (z - 1) * y⁻¹ := by
    rw [← hty, mul_assoc, sub_mul, mul_inv_cancel₀ hy0.ne', one_mul]
  have hinv : y⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hy0 two_pos]
    linarith
  have hinv0 : 0 ≤ y⁻¹ := (inv_pos.2 hy0).le
  nlinarith [mul_le_mul_of_nonneg_left hlog ht0.le]

/-- The sum of the first `J` powers `1, x, …, x ^ (J - 1)` of a real number `x > 1` is at most
`x ^ J / log x`. -/
theorem geom_sum_le_pow_div_log {x : ℝ} (hx : 1 < x) (J : ℕ) :
    ∑ j ∈ Finset.range J, x ^ j ≤ x ^ J / log x :=
  (TauCeti.geom_sum_le_pow_div_sub_one hx J).trans <| div_le_div_of_nonneg_left (by positivity)
    (log_pos hx) (log_le_sub_one_of_pos (zero_lt_one.trans hx))

/-- For `|w| ≤ δ ≤ 1`, `2 log (1 + w / 2)` differs from `w - w² / 4` by at most `δ w²`. -/
theorem abs_two_mul_log_one_add_div_two_sub_le {δ w : ℝ} (hδ : δ ≤ 1) (hw : |w| ≤ δ) :
    |2 * log (1 + w / 2) - w + w ^ 2 / 4| ≤ δ * w ^ 2 := by
  have h2 : |-(w / 2)| = |w| / 2 := by rw [abs_neg, abs_div, abs_two]
  have h := abs_neg_log_one_sub_sub_sum_Icc_le (x := -(w / 2)) (by rw [h2]; linarith) 2
  rw [h2, sub_neg_eq_add] at h
  norm_num [Finset.sum_Icc_succ_top] at h
  have h3 : |w| ^ 3 ≤ δ * w ^ 2 := by
    rw [pow_succ', ← sq_abs w]
    gcongr
  rw [abs_le] at h ⊢
  constructor <;> linarith [pow_nonneg (abs_nonneg w) 3]

end Real

namespace TauCeti

open _root_.Real

/-- Shifting by `r ≥ 0` raises the logarithm of `T ≥ 1` by at most `log (1 + r)`:
`log (T + r) - log T ≤ log (1 + r)`, since `T + r ≤ T (1 + r)`. -/
theorem log_add_sub_log_le_log_one_add {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) :
    log (T + r) - log T ≤ log (1 + r) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  rw [sub_le_iff_le_add, ← log_mul (by positivity) hT0.ne']
  exact log_le_log (by positivity) (by nlinarith)

/-- For `T ≥ 1` and `log r ≥ 1`,
`log (T + r) - log T ≤ log (1 + |r|) ≤ log |r| + log 2 ≤ 2 log r`, as `log 2 < 1`. No sign condition
on `r` is needed, since `log r = log |r|` and `|T + r| ≤ T + |r|`. -/
theorem log_add_sub_log_le_two_mul_log {T r : ℝ} (hT : 1 ≤ T) (hlog : 1 ≤ log r) :
    log (T + r) - log T ≤ 2 * log r := by
  have h := log_one_add_le_posLog (x := |r|)
  rw [posLog_apply, log_abs, max_eq_right (by linarith)] at h
  have h₂ : log (T + r) ≤ log (T + |r|) := by
    rw [← log_abs (T + r)]
    rcases eq_or_ne (T + r) 0 with h₀ | h₀
    · rw [h₀, abs_zero, log_zero]
      exact log_nonneg (by linarith [abs_nonneg r])
    · exact log_le_log (abs_pos.2 h₀) ((abs_add_le T r).trans (by rw [abs_of_pos (by linarith)]))
  linarith [log_add_sub_log_le_log_one_add hT (abs_nonneg r),
    log_lt_sub_one_of_pos two_pos (by norm_num)]

/-- **A power with a small logarithm is at most `1 + 2 ε`.** For every real `z`, if `log z ≤ L`
and `n L ≤ ε` with `0 ≤ ε ≤ 1 / 2`, then `z^n ≤ 1 + 2 ε`. -/
theorem pow_le_one_add_two_mul_of_log_le {z L ε : ℝ} {n : ℕ} (hzL : log z ≤ L) (hL : n * L ≤ ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) : z ^ n ≤ 1 + 2 * ε := by
  have h := abs_rpow_le_exp_log_mul z n
  rw [rpow_natCast, mul_comm] at h
  -- `z ^ n ≤ |z ^ n| ≤ exp (n log z) ≤ exp ε ≤ 1 / (1 - ε) ≤ 1 + 2 ε`.
  calc z ^ n ≤ exp (n * log z) := (le_abs_self _).trans h
    _ ≤ exp ε := exp_le_exp.2 ((mul_le_mul_of_nonneg_left hzL (Nat.cast_nonneg n)).trans hL)
    _ ≤ 1 / (1 - ε) := exp_bound_div_one_sub_of_interval hε0 (by linarith)
    _ ≤ 1 + 2 * ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]

/-- If `1 < b` and `0 < m`, a lower bound `m * log b ≤ log N` implies `b ^ m ≤ N` over the
naturals. The logarithmic bound itself forces `N` to be positive. -/
theorem pow_le_of_mul_log_le_log {b N m : ℕ} (hb : 1 < b) (hm : 0 < m)
    (hN : m * log b ≤ log N) : b ^ m ≤ N := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : 0 < (m : ℝ) * log b := mul_pos (Nat.cast_pos.mpr hm) (log_pos hb')
  have hN' := (log_pos_iff (Nat.cast_nonneg N)).mp (hpos.trans_le hN)
  exact_mod_cast (pow_le_iff_le_log (zero_lt_one.trans hb') (zero_lt_one.trans hN')).mpr hN

/-- Explicit decimal lower bound `0.4054 < log (3 / 2)`. -/
theorem lt_log_three_halves : (0.4054 : ℝ) < log (3 / 2) := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have hb := exp_bound' (x := (0.4054 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb ⊢
  linarith

/-- Explicit decimal lower bound `1.9365 < log 7`, from `log (8 / 7) ≤ 8 / 7 - 1`. -/
theorem lt_log_seven : (1.9365 : ℝ) < log 7 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h
  push_cast at h
  linarith [log_two_gt_d9]

/-- Explicit decimal lower bound `2.302585 < log 10`, from `log 10 = log 2 + log 5`. -/
theorem lt_log_ten : (2.302585 : ℝ) < log 10 := by
  rw [log_ten_eq]
  linarith [log_two_gt_d9, log_five_gt_d9]

/-- Explicit decimal lower bound `5.3459 < log 210`, from `210 = 2³ · 5² · (21 / 20)` and
`log (21 / 20) ≥ 1 - 20 / 21`. -/
theorem lt_log_two_hundred_ten : (5.3459 : ℝ) < log 210 := by
  have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
  rw [show (210 : ℝ) = 2 ^ 3 * 5 ^ 2 * (21 / 20) by norm_num, log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num), log_pow, log_pow]
  norm_num at h ⊢
  linarith [log_two_gt_d9, log_five_gt_d9]

/-- Lower bound `-0.366513 ≤ log (log 2)`. -/
theorem le_log_log_two : (-0.366513 : ℝ) ≤ log (log 2) := by
  rw [le_log_iff_exp_le (log_pos one_lt_two), exp_neg]
  refine (inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 0.6931471803) ?_).trans log_two_gt_d9.le
  refine le_trans ?_ (sum_le_exp_of_nonneg (x := (0.366513 : ℝ)) (by norm_num) 8)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

/-- Upper bound `log (log 2) ≤ -0.366512`. -/
theorem log_log_two_le : log (log 2) ≤ -0.366512 := by
  rw [log_le_iff_le_exp (log_pos one_lt_two), exp_neg]
  refine log_two_lt_d9.le.trans (le_inv_of_le_inv₀ (exp_pos _) ?_)
  have hb := exp_bound' (x := (0.366512 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb
  linarith

/-- Calibrate a union bound for `k + 1` events. For `k ≥ 1` the exponential is `β / (2 k)`,
and for `k = 0` it is `β / 2` since `log 0 = 0`. -/
theorem add_one_mul_exp_neg_log_add_log_le {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (k + 1) * exp (-(log k + log (2 / β))) ≤ β := by
  rw [exp_neg, exp_add, exp_log (by positivity : 0 < 2 / β)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [inv_div]
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [exp_log (by positivity)]
  field_simp
  nlinarith

/-- The constant `3 log₁₂ 10` is greater than `2.77`. -/
theorem lt_three_mul_logb_twelve_ten : (2.77 : ℝ) < 3 * logb 12 10 := by
  have h := logb_lt_logb (b := (12 : ℝ)) (by norm_num)
    (by positivity : (0 : ℝ) < 12 ^ 37)
    (by norm_num : (12 : ℝ) ^ 37 < 10 ^ 40)
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

/-- The constant `3 log₁₂ 10` is less than `2.78`. -/
theorem three_mul_logb_twelve_ten_lt : 3 * logb 12 10 < (2.78 : ℝ) := by
  have h := logb_lt_logb (b := (12 : ℝ)) (by norm_num)
    (by positivity : (0 : ℝ) < 10 ^ 150)
    (by norm_num : (10 : ℝ) ^ 150 < 12 ^ 139)
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

end TauCeti
