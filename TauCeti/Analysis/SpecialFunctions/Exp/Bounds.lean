/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Elementary bounds for the real exponential

Every affine function `A x + B` is eventually smaller than `exp (a x)` when `0 < a`, and
`(A x + B) exp (-(a x))` tends to `0`; for `0 < a`, `e^{t a} b` stays bounded as `t → +∞` only for
`b = 0`. For `0 < x` the function `x / (exp x - 1)`, the generating function of the Bernoulli
numbers, lies between `exp (-x)` and `1`. With `q = exp (-x)` it is `x q / (1 - q)`, the rescaled
mean of the geometric weights `(1 - q) q ^ k`, so these bounds control geometric averages as
`q ↑ 1`.

Comparing a real power `y ^ ε` with an exponential level `exp (-t)` amounts to comparing `y`
with the rescaled level `exp (-(t / ε))`. Similarly, a two-sided logarithmic approximation
`|log x - y| ≤ C` for `0 < x` is equivalent to the multiplicative bounds
`exp (-C) * exp y ≤ x ≤ exp C * exp y`. For `σ ≥ 0` and `c > 0` the function `x ^ σ exp (-c x)`
is bounded on `x ≥ 0`; for every real `σ` it is bounded on every half-line `x ≥ x₀` with `x₀ > 0`.

## Main results

* `TauCeti.mul_exp_one_sub_lt_one`: `x exp (1 - x) < 1` for `x ≠ 1`.
* `TauCeti.mul_exp_neg_sq_div_two_le`: `s exp (-(s² / 2)) ≤ exp (-(1 / 2))` for every real `s`.
* `Real.one_add_le_exp_sub_sq_div_four`: `1 + v ≤ exp (v - v² / 4)` for `0 ≤ v ≤ 1 / 8`.
* `TauCeti.two_mul_add_one_le_two_mul_exp_half`: `2 u + 1 ≤ 2 exp (u / 2)` for every real `u`.
* `TauCeti.eventually_mul_add_lt_exp_mul`: `A x + B < exp (a x)` eventually, for `0 < a`.
* `TauCeti.tendsto_mul_add_mul_exp_neg_mul_atTop_nhds_zero`: `(A x + B) exp (-(a x)) → 0` as
  `x → ∞`, for `0 < a`.
* `TauCeti.eq_zero_of_eventually_abs_exp_mul_le`: if `|e^{t a} b|` is eventually bounded as
  `t → +∞` and `0 < a`, then `b = 0`.
* `TauCeti.exists_pos_eventually_forall_le_mul_exp`: finitely many eventual exponential bounds
  `f i s t ≤ A_i exp (-κ_i s)` combine into one, with the slowest rate and the largest constant.
* `TauCeti.exists_pos_eventually_le_mul_exp_of_forall_le_mul_exp_abs`: two exponential bounds in
  `|s|` for `|s|` large combine into one-sided bounds near `-∞` and `∞`, with the slower rate and
  the larger constant.
* `TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`: exponential bounds on a neck
  `|s - R_k| ≤ R_k - ρ`, beyond it and on a family of ends combine into one, with the slowest rate,
  the largest constant and the largest height.
* `TauCeti.exists_pos_forall_mem_eventually_le_mul_exp`: exponential bounds on finitely many ends
  combine into one, with the slowest rate, the largest constant and the largest height.
* `TauCeti.not_exists_ofReal_mul_exp_le_mul_exp`: for `K > 0` and `k < μ`, `K exp (-k t)` is not
  eventually bounded by `C exp (-μ t)`, so an exponential rate `k` cannot be improved.
* `TauCeti.exp_neg_le_div_exp_sub_one`: `exp (-x) ≤ x / (exp x - 1)` for `0 < x`.
* `TauCeti.div_exp_sub_one_le_one`: `x / (exp x - 1) ≤ 1` for `0 ≤ x`.
* `TauCeti.one_div_sub_one_le_exp_neg_div_one_sub_exp_neg`: `1 / t - 1 ≤ exp (-t) / (1 - exp (-t))`
  for every real `t`, and
  `TauCeti.one_div_sub_one_div_two_le_exp_neg_div_one_sub_exp_neg_sq`:
  `(1 / t - 1) / 2 ≤ exp (-t) / (1 - exp (-t) ^ 2)` for every real `t`.
* `TauCeti.mul_inv_one_sub_exp_neg_le`: `x / (1 - exp (-x)) ≤ 2 ^ x` for `0 < x`.
* `TauCeti.sq_add_add_half_div_sq_sub_add_half_le_exp_two_div`:
  the quadratic quotient `(t² + t + 1/2) / (t² - t + 1/2)` is bounded by `exp (2 / t)`
  for `t ≥ 0`.
* `TauCeti.min_one_div_two_le_one_sub_exp_neg`: `min 1 t / 2 ≤ 1 - exp (-t)` for `0 ≤ t`, and its
  half-scale form `TauCeti.min_one_div_four_le_one_sub_exp_neg_half`.
* `Real.exp_neg_add_sub_one_nonneg`: `0 ≤ exp (-x) + x - 1` for every real `x`.
* `Real.one_sub_exp_neg_div_two_nonneg`: `0 ≤ 1 - exp (-t) / 2` for `0 ≤ t`.
* `Real.one_sub_exp_neg_ne_zero`: `1 - exp (-t) ≠ 0` for `t ≠ 0`.
* `Real.one_sub_exp_neg_pos`: `0 < 1 - exp (-a)` for `0 < a`, and
  `Real.one_sub_mul_one_sub_exp_neg_pos`: `0 < 1 - p (1 - exp (-a))` for `0 ≤ a` and `p ≤ 1`.
* `TauCeti.exp_neg_le_rpow_iff`: `exp (-t) ≤ y ^ ε ↔ exp (-(t / ε)) ≤ y` for `0 ≤ y`, `0 < ε`.
* `TauCeti.abs_log_sub_le_iff`: `|log x - y| ≤ C ↔ exp (-C) * exp y ≤ x ∧ x ≤ exp C * exp y` for
  `0 < x`.
* `TauCeti.abs_log_div_le_iff`: `|log (y / x)| ≤ C ↔ exp (-C) * x ≤ y ∧ y ≤ exp C * x` for
  `0 < x` and `0 < y`.
* `TauCeti.exp_neg_le_factorial_div_pow`: `exp (-y) ≤ n! / yⁿ` for `0 < y`.
* `TauCeti.pow_le_factorial_mul_exp_one_pow`: `nⁿ ≤ n! eⁿ` for every natural `n`.
* `TauCeti.two_mul_sub_one_pow_le_factorial_mul_two_mul_exp_one_pow`: `(2n - 1)ⁿ ≤ n! (2e)ⁿ` for
  every natural `n`.
* `TauCeti.pow_mul_factorial_rpow_mul_pow_le_exp`: `A^N (N!)^s r^N ≤ exp (-N)` for `0 ≤ s`,
  `A, r ≥ 0` and `N^s e A r ≤ 1`, the optimal-truncation estimate for Gevrey series.
* `TauCeti.exp_neg_mul_le_factorial_rpow_mul`:
  `exp (-A exp (-x / s)) ≤ (N!)^s ((s / A)^s)^N exp (N x)` for `0 < s`, `0 < A`.
* `TauCeti.abs_mul_exp_add_mul_le`: for `0 < δ` and `|t - t₀| ≤ δ`,
  `|b exp (a + t b)| ≤ δ⁻¹ (exp (a + (t₀ + 2δ) b) + exp (a + (t₀ - 2δ) b))`.
* `TauCeti.exists_rpow_mul_exp_neg_mul_le`: `x ^ σ exp (-c x)` is bounded on `x ≥ 0`, for `0 ≤ σ`,
  `0 < c`.
* `TauCeti.exists_rpow_mul_exp_neg_mul_le_of_le`: `x ^ σ exp (-c x)` is bounded on `x ≥ x₀`, for
  every real `σ` and `0 < c`, `0 < x₀`.
* `TauCeti.abs_exp_sub_one_le_mul_exp_abs`: `|exp t - 1| ≤ |t| exp |t|` for every real `t`.
* `TauCeti.exp_neg_mul_abs_sub_le_abs_exp_sub_exp`: `exp (-M) |a - b| ≤ |exp a - exp b|` for
  `a, b ≥ -M`.
* `TauCeti.exists_le_and_mul_sub_eq_mul_exp_sub_exp`: the difference quotient of `κ exp` is at
  least `c²` when `κ exp a, κ exp b ≥ c²`.
* `TauCeti.exists_forall_le_and_mul_sub_eq_mul_exp_sub_exp`: the same, for the values of two
  functions on a set, with the quotient chosen as a function.
* `TauCeti.abs_exp_sub_one_le_mul_exp`: `|exp t - 1| ≤ a exp b` when `|t| ≤ a` and `|t| ≤ b`.
* `TauCeti.abs_exp_mul_sub_exp_mul_le`: `|exp a u - exp b v| ≤ exp a (|u - v| + s exp D |v|)`
  when `|a - b| ≤ s` and `|a - b| ≤ D`.
* `TauCeti.exp_sub_one_sq_le_two_mul_sq_mul_cosh`: `(exp t - 1)² ≤ 2 t² cosh (2t)` for every real
  `t`.
* `TauCeti.abs_exp_neg_le_one`: `|exp (-t)| ≤ 1` for `0 ≤ t`, and
  `TauCeti.abs_sqrt_one_sub_exp_le_one`: `|√(1 - exp t)| ≤ 1` for every real `t`. With `-(2 t)` in
  place of `t`, these bound the coefficients `exp (-t)`, `√(1 - exp (-(2 t)))` of the
  Ornstein–Uhlenbeck semigroup.
* `TauCeti.two_mul_exp_neg_three_pi_div_four_lt_one_div_four`: the numerical bound
  `2 exp (-3π/4) < 1/4`.
* `TauCeti.fourteen_le_two_mul_exp_two_pi`: the numerical bound `14 ≤ 2 exp (2π)`.
* `TauCeti.two_mul_exp_two_pi_mul_add_one_le`: `2 exp (2π s) + 1 ≤ 2 exp (2π (s + 1))` for
  `s ≥ -1`.
* `Real.abs_exp_sub_exp_le`: `|exp a - exp b| ≤ exp M * |a - b|` for `a, b ≤ M`.
* `TauCeti.prod_range_one_add_le_exp_mul_one_add`: `∏_{j < K} (1 + a j) ≤ exp c * (1 + A)` for
  `0 ≤ a j ≤ A` whose partial sums before each nonzero term are at most `c`.
* `TauCeti.pow_mul_exp_neg_mul_le`: `t ^ m exp (-a t) ≤ m! / a ^ m` for `0 < a`, `0 ≤ t`.
* `TauCeti.pow_mul_exp_neg_mul_div_factorial_le_profile`: a sharper bound for the factorial-
  normalized kernel, expressed in the rescaled coordinate `t = a u / k`.
* `TauCeti.exp_neg_mul_mul_pow_div_factorial_le_one`: `exp (-(u t)) (u ^ k / k!) ≤ 1` for
  `0 ≤ u ≤ 1` and `0 ≤ t`.
* `TauCeti.one_add_pow_mul_exp_neg_mul_le`, `TauCeti.one_add_pow_mul_exp_neg_add_mul_le`:
  `(1 + t) ^ n exp (-a t) ≤ n! exp a / a ^ n` and
  `(1 + t) ^ n exp (-(a + b) t) ≤ (n! exp a / a ^ n) exp (-b t)` for `0 < a`, `-1 ≤ t`.
* `TauCeti.inv_pow_add_pow_mul_exp_neg_mul_sub_one_sq_div_le`:
  `((y ^ m)⁻¹ + y ^ m) exp (-a ((y - 1)² / y)) ≤ 2 max (m! / (a / 4) ^ m) (2 ^ m)` for `0 < a`,
  `0 < y`.
* `TauCeti.exp_neg_mul_mul_le`: `x exp (-r x) ≤ (2 / δ) exp (-(δ / 2) x)` for `0 < δ ≤ r`.
* `TauCeti.exp_neg_sub_mul_le_of_le`: `exp (-(x - σ) t) ≤ exp (-(x - σ) δ)` for `σ ≤ x` and
  `δ ≤ t`.
* `Real.pow_le_exp_mul`: `x ^ k ≤ exp (k x)` for `0 ≤ x` and every natural `k`.
* `Real.exp_le_pow_of_exp_one_le`: `exp y ≤ x ^ n` for `exp 1 ≤ x` and `y ≤ n`.
* `TauCeti.exp_div_pow_le_exp_div_pow`: `exp t / d ^ k ≤ exp c / s ^ k` for `0 < s`, `0 ≤ d` and
  `k (s / d - 1) + t ≤ c`.
* `TauCeti.one_add_mul_le_one_add_mul_exp_mul_sub_one`:
  `1 + a x ≤ (1 + a) exp (a (x - 1))` for every real `a` and `x ≥ 1`.
* `TauCeti.inv_one_sub_le_one_add_mul_exp_sq_div_one_sub_sq`:
  `(1 - x)⁻¹ ≤ (1 + x) exp (t² / (1 - t²))` for `0 ≤ x ≤ t < 1`.
* `TauCeti.mul_le_mul_one_add_abs_rpow_mul_exp`: product bound for two polynomial–exponential
  profiles `C * (1 + |y|) ^ R * exp (α * |y|)` with signed rates.
* `TauCeti.exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le`: `exp (c u) ≤ exp (|c| A) exp (c v)`
  for `|u - v| ≤ A`, with its squared form `TauCeti.sq_exp_mul_le_of_abs_sub_le`.
* `TauCeti.one_add_abs_add_rpow_mul_exp_le`: for `|a| ≤ m`,
  `(1 + |a + y|) ^ q exp (c |a + y|) ≤ (1 + m) ^ |q| exp (|c| m) (1 + |y|) ^ q exp (c |y|)`.
* `TauCeti.one_add_abs_add_mul_pow_mul_exp_le`: its affine form, for a natural exponent `K`,
  `(1 + |a + d t|) ^ K exp (r |a + d t|) ≤
  ((1 + |a|) (1 + |d|)) ^ K exp (|r| |a|) (1 + |t|) ^ K exp (r |d| |t|)`.
* `TauCeti.two_mul_mul_exp_lt_of_le_two_pow`: numerical exponential bound
  `2 * cardI * q * exp (-2 * (η * N)² / N) < 1` when `cardI ≤ 2 ^ m` and `m + q + 1 ≤ 2 η² N`
  (used as a union bound at deviation threshold `|η| * N`).
* `Continuous.exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atBot` and
  `Continuous.exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atTop`: a continuous function
  bounded by an exponential near an end is bounded by a two-sided exponential `C exp (-μ |s|)` on
  every half-line towards that end.
-/

public section

open Filter Real
open scoped Nat Topology

namespace TauCeti

/-- `x exp (1 - x) < 1` for `x ≠ 1`, a rescaling of `x + 1 < exp x` for `x ≠ 0`. -/
theorem mul_exp_one_sub_lt_one {x : ℝ} (hx : x ≠ 1) : x * exp (1 - x) < 1 := by
  have h := add_one_lt_exp (sub_ne_zero.2 hx)
  rw [sub_add_cancel] at h
  calc x * exp (1 - x) < exp (x - 1) * exp (1 - x) := by gcongr
    _ = 1 := by rw [← exp_add, sub_add_sub_cancel, sub_self, exp_zero]

/-- `s exp (-(s² / 2)) ≤ exp (-(1 / 2))` for every real `s`, with equality at `s = 1`: the
maximum of `s ↦ s exp (-(s² / 2))`. -/
theorem mul_exp_neg_sq_div_two_le (s : ℝ) : s * exp (-(s ^ 2 / 2)) ≤ exp (-(1 / 2)) := by
  -- `s ≤ (s² + 1) / 2 ≤ exp ((s² - 1) / 2)`.
  have h : s ≤ exp ((s ^ 2 - 1) / 2) := by
    nlinarith [add_one_le_exp ((s ^ 2 - 1) / 2), sq_nonneg (s - 1)]
  calc s * exp (-(s ^ 2 / 2)) ≤ exp ((s ^ 2 - 1) / 2) * exp (-(s ^ 2 / 2)) := by gcongr
    _ = exp (-(1 / 2)) := by rw [← exp_add]; ring_nf

/-- For `0 ≤ v ≤ 1 / 8`, `1 + v ≤ exp (v - v² / 4)`, from the alternating series of
`log (1 + v)` (`Real.abs_log_sub_add_sum_range_le`). -/
theorem _root_.Real.one_add_le_exp_sub_sq_div_four {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 8) :
    1 + v ≤ Real.exp (v - v ^ 2 / 4) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -v)
    (by rw [abs_neg, abs_of_nonneg hv0]; linarith) 2
  rw [abs_neg, abs_of_nonneg hv0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have h' := (abs_le.1 h).2
  have h3 : v ^ 3 / (1 - v) ≤ v ^ 2 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - 5 * v by linarith)]
  rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + v)]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The line `2 * u + 1` lies below `2 * exp (u / 2)`. -/
theorem two_mul_add_one_le_two_mul_exp_half (u : ℝ) : 2 * u + 1 ≤ 2 * exp (u / 2) := by
  have h1 : 2 ≤ exp (3 / 4) := by
    rw [← log_le_iff_le_exp two_pos]
    linarith [log_two_lt_d9]
  have h2 : exp (u / 2) = exp (3 / 4) * exp (u / 2 - 3 / 4) := by
    rw [← exp_add]
    ring_nf
  nlinarith [add_one_le_exp (u / 2 - 3 / 4), exp_pos (u / 2 - 3 / 4)]

/-- An affine function of `x` is eventually smaller than `exp (a x)` when `0 < a`. -/
theorem eventually_mul_add_lt_exp_mul {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    ∀ᶠ x in atTop, A * x + B < exp (a * x) := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop 1 a ha).eventually_gt_atTop (|A| + |B|),
    eventually_ge_atTop 1] with x hx hx1
  rw [rpow_one, lt_div_iff₀ (by linarith)] at hx
  nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self A)) (by linarith : (0 : ℝ) ≤ x),
    mul_nonneg (abs_nonneg B) (by linarith : (0 : ℝ) ≤ x - 1), le_abs_self B]

/-- An affine function of `x` times `exp (-(a x))` tends to `0` as `x → ∞`, for `0 < a`. -/
theorem tendsto_mul_add_mul_exp_neg_mul_atTop_nhds_zero {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    Tendsto (fun x ↦ (A * x + B) * exp (-(a * x))) atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).const_mul A
  have h₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).const_mul B
  simpa [rpow_one, rpow_zero, add_mul, mul_assoc] using h₁.add h₀

/-- A product `e^{t a} b` with `0 < a` that is eventually bounded in absolute value as `t → +∞`
has `b = 0`, since otherwise it is unbounded. -/
theorem eq_zero_of_eventually_abs_exp_mul_le {a b C : ℝ} (ha : 0 < a)
    (h : ∀ᶠ t in atTop, |exp (t * a) * b| ≤ C) : b = 0 := by
  by_contra hb
  have hT : Tendsto (fun t ↦ |exp (t * a) * b|) atTop atTop := by
    simp only [abs_mul, abs_exp]
    exact (tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha)).atTop_mul_const (abs_pos.2 hb)
  obtain ⟨t, h1, h2⟩ := (h.and (hT.eventually_gt_atTop C)).exists
  exact (h2.trans_le h1).false

/-- Eventual exponential bounds `f i s t ≤ A_i exp (-κ_i s)` with rates `κ_i > 0`, for finitely
many indices `i`, combine into one bound `f i s t ≤ A exp (-κ s)` for all `i`, with the slowest
rate `κ = min_i κ_i` and the largest constant `A = max_i max A_i 0`. -/
theorem exists_pos_eventually_forall_le_mul_exp {ι α : Type*} [Finite ι] {f : ι → ℝ → α → ℝ}
    (h : ∀ i, ∃ κ > 0, ∃ A, ∀ᶠ s in atTop, ∀ t, f i s t ≤ A * exp (-(κ * s))) :
    ∃ κ > 0, ∃ A, ∀ᶠ s in atTop, ∀ i t, f i s t ≤ A * exp (-(κ * s)) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, 0, Eventually.of_forall fun _ i ↦ isEmptyElim i⟩
  cases nonempty_fintype ι
  choose κ hκ A hA using h
  set κ₀ := Finset.univ.inf' Finset.univ_nonempty κ
  set A₀ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ max (A i) 0
  refine ⟨κ₀, (Finset.lt_inf'_iff _).2 fun i _ ↦ hκ i, A₀, ?_⟩
  filter_upwards [eventually_all.2 hA, eventually_ge_atTop 0] with s hs hs₀ i t
  have hκi : κ₀ ≤ κ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hAi : max (A i) 0 ≤ A₀ := Finset.le_sup' (fun i ↦ max (A i) 0) (Finset.mem_univ i)
  calc f i s t ≤ A i * exp (-(κ i * s)) := hs i t
    _ ≤ A₀ * exp (-(κ₀ * s)) := mul_exp_neg_mul_le_mul_exp_neg_mul ((le_max_left _ _).trans hAi)
      ((le_max_right _ _).trans hAi) hκi hs₀

/-- **A common rate for two exponential estimates at the ends.** Let `a₁ s t` and `b₁ s t` be at
most `C₁ e^{-κ₁ |s|}` for `s ≤ -R₁` and for `s ≥ R₁` respectively, and `a₂ s t` and `b₂ s t` at most
`C₂ e^{-κ₂ |s|}` for `s ≤ -R₂` and for `s ≥ R₂`, for all `t` in a set `I`, with `κ₁, κ₂ > 0`. Then
for one `κ > 0` and one `C` the `aᵢ s t` are at most `C e^{κ s}` near `-∞` and the `bᵢ s t` at most
`C e^{-κ s}` near `∞`, uniformly in `t ∈ I`. -/
theorem exists_pos_eventually_le_mul_exp_of_forall_le_mul_exp_abs {ι : Type*} {I : Set ι}
    {a₁ b₁ a₂ b₂ : ℝ → ι → ℝ} {κ₁ κ₂ C₁ C₂ R₁ R₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h₁ : ∀ s, ∀ t ∈ I, (s ≤ -R₁ → a₁ s t ≤ C₁ * exp (-(κ₁ * |s|))) ∧
      (R₁ ≤ s → b₁ s t ≤ C₁ * exp (-(κ₁ * |s|))))
    (h₂ : ∀ s, ∀ t ∈ I, (s ≤ -R₂ → a₂ s t ≤ C₂ * exp (-(κ₂ * |s|))) ∧
      (R₂ ≤ s → b₂ s t ≤ C₂ * exp (-(κ₂ * |s|)))) :
    ∃ κ > 0, ∃ C, (∀ᶠ s in atBot, ∀ t ∈ I, a₁ s t ≤ C * exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ I, b₁ s t ≤ C * exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ I, a₂ s t ≤ C * exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ I, b₂ s t ≤ C * exp (-(κ * s)) := by
  -- Reflect the bounds near `-∞` to `+∞` and combine the four of them.
  have hend {f : ℝ → ι → ℝ} {κ' C' R' : ℝ} (hκ' : 0 < κ')
      (hf : ∀ s, R' ≤ s → ∀ t ∈ I, f s t ≤ C' * exp (-(κ' * |s|))) :
      ∃ κ > 0, ∃ A, ∀ᶠ s in atTop, ∀ t : I, f s t ≤ A * exp (-(κ * s)) :=
    ⟨κ', hκ', C', by
      filter_upwards [eventually_ge_atTop R', eventually_ge_atTop 0] with s hs hs0 t
      simpa only [abs_of_nonneg hs0] using hf s hs t t.property⟩
  obtain ⟨κ, hκ, C, h⟩ := exists_pos_eventually_forall_le_mul_exp (α := I)
    (f := ![fun s t ↦ a₁ (-s) t, fun s t ↦ b₁ s t, fun s t ↦ a₂ (-s) t, fun s t ↦ b₂ s t])
    fun i ↦ by
      fin_cases i
      · exact hend hκ₁ fun s hs t ht ↦ by simpa using (h₁ (-s) t ht).1 (neg_le_neg hs)
      · exact hend hκ₁ fun s hs t ht ↦ (h₁ s t ht).2 hs
      · exact hend hκ₂ fun s hs t ht ↦ by simpa using (h₂ (-s) t ht).1 (neg_le_neg hs)
      · exact hend hκ₂ fun s hs t ht ↦ (h₂ s t ht).2 hs
  have hbot := tendsto_neg_atBot_atTop.eventually h
  refine ⟨κ, hκ, C, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hbot] with s hs t ht
    simpa using hs 0 ⟨t, ht⟩
  · filter_upwards [h] with s hs t ht
    simpa using hs 1 ⟨t, ht⟩
  · filter_upwards [hbot] with s hs t ht
    simpa using hs 2 ⟨t, ht⟩
  · filter_upwards [h] with s hs t ht
    simpa using hs 3 ⟨t, ht⟩

/-- **One choice of constants for the neck, beyond it and on the ends.** Bounds
`f_k(s, t) ≤ C_A e^{-κ_A (R_k - |s - R_k|)}` on the neck `|s - R_k| ≤ R_k - ρ_A` and
`g_k(s, t) ≤ C_A e^{-κ_A (s - 2 R_k)}` for `s ≥ 2 R_k + ρ_A`, together with bounds
`h_{r,k}(s, t) ≤ C_B e^{-κ_B s}` for `s ≥ ρ_B` on every end `r ∈ E`, all hold with the constant
`max (max C_A C_B) 0`, the slower rate `min κ_A κ_B` and the larger height `max ρ_A ρ_B`. This
merges the neck bounds of an end that breaks with the bounds on the ends that do not. -/
theorem exists_pos_eventually_le_mul_exp_of_neck_of_ends {ι α : Type*} {l : Filter ι}
    {E : Set α} {R : ι → ℝ} {f g : ι → ℝ → ℝ → ℝ} {h : α → ι → ℝ → ℝ → ℝ}
    (hA : ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f k s t ≤ C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g k s t ≤ C * exp (-(κ * (s - 2 * R k)))))
    (hB : ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s))) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f k s t ≤ C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g k s t ≤ C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        h r k s t ≤ C * exp (-(κ * s))) := by
  obtain ⟨CA, κA, hκA, ρA, hρA, hneckA, hfarA⟩ := hA
  obtain ⟨CB, κB, hκB, ρB, hρB, hB⟩ := hB
  set C := max (max CA CB) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hρA' := le_max_left ρA ρB
  have hρB' := le_max_right ρA ρB
  refine ⟨C, min κA κB, lt_min hκA hκB, max ρA ρB, hρA.trans hρA', ?_, ?_, fun r hr ↦ ?_⟩
  · filter_upwards [hneckA] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_left _ _)) hC (min_le_left _ _)
      (by linarith [abs_nonneg (s - R k)]))
  · filter_upwards [hfarA] with k hk s hs t ht
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_left _ _)) hC (min_le_left _ _) (by linarith))
  · filter_upwards [hB r hr] with k hk s hs t ht
    exact (hk s (hρB'.trans hs) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_right _ _).trans (le_max_left _ _)) hC (min_le_right _ _)
      (hρB.trans (hρB'.trans hs)))

/-- **One choice of constants for finitely many ends.** Eventual bounds
`h_{r,k}(s, t) ≤ C_r e^{-κ_r s}` for `s ≥ ρ_r` and `t ∈ [0, 1]`, with `κ_r > 0` and `ρ_r ≥ 0`, for
every member `r` of a finite set `E`, all hold with one constant, the slowest rate and the largest
height. This merges the bounds on the ends of a punctured surface that do not break. -/
theorem exists_pos_forall_mem_eventually_le_mul_exp {ι α : Type*} {l : Filter ι}
    {E : Set α} (hE : E.Finite) {h : α → ι → ℝ → ℝ → ℝ}
    (hB : ∀ r ∈ E, ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s))) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h r k s t ≤ C * exp (-(κ * s)) := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨0, 1, one_pos, 0, le_rfl, fun r hr ↦ absurd hr (Set.notMem_empty r)⟩
  | @insert a E _ _ ih =>
    obtain ⟨Ca, κa, hκa, ρa, hρa, ha⟩ := hB a (Set.mem_insert a E)
    obtain ⟨CE, κE, hκE, ρE, hρE, hE⟩ := ih fun r hr ↦ hB r (Set.mem_insert_of_mem a hr)
    have hC : 0 ≤ max (max Ca CE) 0 := le_max_right _ _
    refine ⟨max (max Ca CE) 0, min κa κE, lt_min hκa hκE, max ρa ρE,
      hρa.trans (le_max_left _ _), fun r hr ↦ ?_⟩
    -- Each bound holds with the larger constant, the slower rate and the larger height.
    rcases Set.mem_insert_iff.1 hr with rfl | hr
    · filter_upwards [ha] with k hk s hs t ht
      exact (hk s ((le_max_left _ _).trans hs) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
        ((le_max_left _ _).trans (le_max_left _ _)) hC (min_le_left _ _)
        (hρa.trans ((le_max_left _ _).trans hs)))
    · filter_upwards [hE r hr] with k hk s hs t ht
      exact (hk s ((le_max_right _ _).trans hs) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
        ((le_max_right _ _).trans (le_max_left _ _)) hC (min_le_right _ _)
        (hρE.trans ((le_max_right _ _).trans hs)))

/-- **Sharpness of an exponential rate.** For `K > 0` and `k < μ`, the function `K exp (-k t)` is
not bounded by `C exp (-μ t)` for large `t`, for any `C > 0`. The comparison is stated for
`ENNReal.ofReal`, the form taken by extended distances decaying at an exponential rate. -/
theorem not_exists_ofReal_mul_exp_le_mul_exp {K k μ : ℝ} (hK : 0 < K) (hμ : k < μ) :
    ¬ ∃ C > 0, ∀ᶠ t in atTop,
      ENNReal.ofReal (K * Real.exp (-(k * t))) ≤ ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  rintro ⟨C, hC, h⟩
  have hgrow : Tendsto (fun t : ℝ ↦ Real.exp ((μ - k) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 hμ))
  obtain ⟨t, ht, hbig⟩ := (h.and (hgrow.eventually_gt_atTop (C / K))).exists
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  -- Multiplying the bound by `exp (μ t)` gives `K exp ((μ - k) t) ≤ C`.
  have hle : K * Real.exp ((μ - k) * t) ≤ C :=
    calc K * Real.exp ((μ - k) * t) = K * Real.exp (-(k * t)) * Real.exp (μ * t) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ C * Real.exp (-(μ * t)) * Real.exp (μ * t) := by gcongr
      _ = C := by simp [Real.exp_neg]
  linarith [(div_lt_iff₀ hK).1 hbig]

/-- For `0 < x`, `exp (-x) ≤ x / (exp x - 1)`. -/
theorem exp_neg_le_div_exp_sub_one {x : ℝ} (hx : 0 < x) : exp (-x) ≤ x / (exp x - 1) := by
  rw [le_div_iff₀ (sub_pos.2 (one_lt_exp_iff.2 hx)), mul_sub, ← exp_add, neg_add_cancel,
    exp_zero, mul_one]
  linarith [add_one_le_exp (-x)]

/-- For `0 ≤ x`, `x / (exp x - 1) ≤ 1`. -/
theorem div_exp_sub_one_le_one {x : ℝ} (hx : 0 ≤ x) : x / (exp x - 1) ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [div_le_one (sub_pos.2 (one_lt_exp_iff.2 hx))]
  linarith [add_one_le_exp x]

/-- For `t ≠ 0`, `1 - exp (-t)` is not zero. -/
theorem _root_.Real.one_sub_exp_neg_ne_zero {t : ℝ} (ht : t ≠ 0) : 1 - exp (-t) ≠ 0 :=
  sub_ne_zero.2 fun h ↦ ht (by simpa using h.symm)

/-- For every real `t`, `1 / t - 1 ≤ exp (-t) / (1 - exp (-t))`. This bounds the real-axis term
in the minor-arc estimates for partition generating functions. -/
theorem one_div_sub_one_le_exp_neg_div_one_sub_exp_neg (t : ℝ) :
    1 / t - 1 ≤ exp (-t) / (1 - exp (-t)) := by
  -- The right side is `1 / w - 1` with `w = 1 - exp (-t)`, and `w ≤ t` with `w` of the sign of `t`.
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hle : 1 - exp (-t) ≤ t := by linarith [one_sub_le_exp_neg t]
  have hne : 1 - exp (-t) ≠ 0 := Real.one_sub_exp_neg_ne_zero ht
  rw [show exp (-t) / (1 - exp (-t)) = 1 / (1 - exp (-t)) - 1 by field_simp; ring]
  gcongr ?_ - 1
  rcases ht.lt_or_gt with ht | ht
  · exact one_div_le_one_div_of_neg_of_le ht hle
  · exact one_div_le_one_div_of_le (sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 ht))) hle

/-- For every real `t`, `(1 / t - 1) / 2 ≤ exp (-t) / (1 - exp (-t) ^ 2)`. -/
theorem one_div_sub_one_div_two_le_exp_neg_div_one_sub_exp_neg_sq (t : ℝ) :
    (1 / t - 1) / 2 ≤ exp (-t) / (1 - exp (-t) ^ 2) := by
  have h := one_div_sub_one_le_exp_neg_div_one_sub_exp_neg t
  set r := exp (-t)
  have hr : 0 < r := exp_pos _
  rcases eq_or_ne (1 - r) 0 with h1 | h1
  · rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, h1, zero_mul, div_zero]
    rw [h1, div_zero] at h
    linarith
  -- `r / (1 - r²) = (1 / (1 - r) - 1 / (1 + r)) / 2 = (r / (1 - r) + 1 - 1 / (1 + r)) / 2`.
  have h2 : 1 + r ≠ 0 := by positivity
  have hsplit : r / (1 - r ^ 2) = (r / (1 - r) + (1 - 1 / (1 + r))) / 2 := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    field_simp
    ring
  have h3 : 1 / (1 + r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [hsplit]
  linarith

/-- The remainder after subtracting the tangent at zero from `exp (-x)` is nonnegative. -/
theorem _root_.Real.exp_neg_add_sub_one_nonneg (x : ℝ) : 0 ≤ exp (-x) + x - 1 :=
  sub_nonneg.2 (sub_le_iff_le_add.1 (one_sub_le_exp_neg x))

/-- For nonnegative `t`, half of `exp (-t)` is at most one. -/
theorem _root_.Real.one_sub_exp_neg_div_two_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - exp (-t) / 2 :=
  sub_nonneg.2 ((half_le_self (exp_pos _).le).trans (exp_le_one_iff.2 (neg_nonpos.2 ht)))

/-- For `a > 0`, `1 − exp (−a)` is positive. -/
theorem _root_.Real.one_sub_exp_neg_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos ha))

/-- For `0 < x`, `x / (1 - exp (-x)) ≤ 2 ^ x`: indeed `x ≤ 2 sinh (x / 2)` gives
`x / (1 - exp (-x)) ≤ exp (x / 2)`, and `exp (1 / 2) ≤ 2`. -/
theorem mul_inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) : x * (1 - exp (-x))⁻¹ ≤ 2 ^ x := by
  have hr := Real.one_sub_exp_neg_pos hx
  have hsinh : x ≤ exp (x / 2) * (1 - exp (-x)) := by
    have h := Real.self_le_sinh_iff.2 (half_pos hx).le
    have he : exp (x / 2) * exp (-x) = exp (-(x / 2)) := by rw [← exp_add]; ring_nf
    rw [Real.sinh_eq] at h
    linarith
  have h2 : exp (x / 2) ≤ 2 ^ x := by
    rw [Real.rpow_def_of_pos two_pos, exp_le_exp]
    nlinarith [Real.log_two_gt_d9]
  rw [← div_eq_mul_inv, div_le_iff₀ hr]
  exact hsinh.trans (mul_le_mul_of_nonneg_right h2 hr.le)

/-- For `t ≥ 0`, the quotient `(t² + t + 1/2) / (t² - t + 1/2)` is at most
`exp (2 / t)`. -/
theorem sq_add_add_half_div_sq_sub_add_half_le_exp_two_div {t : ℝ} (ht : 0 ≤ t) :
    (t ^ 2 + t + 1 / 2) / (t ^ 2 - t + 1 / 2) ≤ exp (2 / t) := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num
  have ha : 0 < t ^ 2 - t + 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hTaylor : 1 + 2 / t + (2 / t) ^ 2 / 2 + (2 / t) ^ 3 / 6 ≤ exp (2 / t) := by
    convert sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 / t) 4 using 1
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (div_le_iff₀ ha).2 (le_trans ?_ (mul_le_mul_of_nonneg_right hTaylor ha.le))
  have hdiff : (1 + 2 / t + (2 / t) ^ 2 / 2 + (2 / t) ^ 3 / 6) * (t ^ 2 - t + 1 / 2) -
      (t ^ 2 + t + 1 / 2) = (t ^ 2 - t + 2) / (3 * t ^ 3) := by field
  have hnonneg := div_nonneg (by linarith : 0 ≤ t ^ 2 - t + 2)
    (by positivity : 0 ≤ 3 * t ^ 3)
  linarith

/-- For nonnegative `t`, the gap `1 - exp (-t)` is at least half of `min 1 t`: it is linear in
`t` up to `t = 1` and bounded below by a constant thereafter. -/
theorem min_one_div_two_le_one_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    min 1 t / 2 ≤ 1 - exp (-t) := by
  have hden : 0 < 1 + t := by linarith
  have hinv : exp (-t) ≤ (1 + t)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ hden (by simpa [add_comm] using add_one_le_exp t)
  have hfrac : min 1 t / 2 ≤ t / (1 + t) := by
    rcases le_total t 1 with h | h
    · rw [min_eq_right h, div_le_div_iff₀ (by norm_num) hden]
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    · rw [min_eq_left h, div_le_div_iff₀ (by norm_num) hden]
      linarith
  calc
    _ ≤ t / (1 + t) := hfrac
    _ = 1 - (1 + t)⁻¹ := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hinv _

/-- For nonnegative `u`, the gap `1 - exp (-(u / 2))` is at least a quarter of `min 1 u`: the
half-scale form of `TauCeti.min_one_div_two_le_one_sub_exp_neg`. -/
theorem min_one_div_four_le_one_sub_exp_neg_half {u : ℝ} (hu : 0 ≤ u) :
    min 1 u / 4 ≤ 1 - exp (-(u / 2)) := by
  have hmin : min 1 u / 2 ≤ min 1 (u / 2) :=
    le_min (by linarith [min_le_left (1 : ℝ) u]) (by linarith [min_le_right (1 : ℝ) u])
  calc
    _ ≤ min 1 (u / 2) / 2 := by linarith
    _ ≤ _ := min_one_div_two_le_one_sub_exp_neg (by positivity)

/-- For `a ≥ 0` and `p ≤ 1`, `1 − p (1 − exp (−a))` is positive: it equals
`(1 − p) (1 − exp (−a)) + exp (−a)`. -/
theorem _root_.Real.one_sub_mul_one_sub_exp_neg_pos {a p : ℝ} (ha : 0 ≤ a) (hp : p ≤ 1) :
    0 < 1 - p * (1 - exp (-a)) := by
  have hle : exp (-a) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 ha)
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hle), exp_pos (-a)]

/-- For `0 ≤ y` and `0 < ε`, the power `y ^ ε` reaches the level `exp (-t)` exactly when `y`
reaches the level `exp (-(t / ε))`. -/
theorem exp_neg_le_rpow_iff {y ε t : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    exp (-t) ≤ y ^ ε ↔ exp (-(t / ε)) ≤ y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [zero_rpow hε.ne', (exp_pos _).not_ge]
  rw [← le_log_iff_exp_le hy, ← le_log_iff_exp_le (rpow_pos_of_pos hy ε), log_rpow hy,
    ← neg_div, div_le_iff₀ hε, mul_comm]

/-- For `0 < x`, a two-sided logarithmic approximation `|log x - y| ≤ C` is equivalent to the
multiplicative bounds `exp (-C) * exp y ≤ x` and `x ≤ exp C * exp y`. -/
theorem abs_log_sub_le_iff {x y C : ℝ} (hx : 0 < x) :
    |log x - y| ≤ C ↔ exp (-C) * exp y ≤ x ∧ x ≤ exp C * exp y := by
  rw [abs_le, sub_le_iff_le_add, le_sub_iff_add_le, ← exp_add, ← exp_add,
    le_log_iff_exp_le hx, log_le_iff_le_exp hx]

/-- For `0 < x` and `0 < y`, the bound `|log (y / x)| ≤ C` is equivalent to the multiplicative
bounds `exp (-C) * x ≤ y` and `y ≤ exp C * x`. -/
theorem abs_log_div_le_iff {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log (y / x)| ≤ C ↔ exp (-C) * x ≤ y ∧ y ≤ exp C * x := by
  rw [log_div hy.ne' hx.ne', abs_log_sub_le_iff hy, exp_log hx]

/-- For `0 < y`, `exp (-y) ≤ n! / yⁿ`: the exponential decays faster than every power. -/
theorem exp_neg_le_factorial_div_pow {y : ℝ} (hy : 0 < y) (n : ℕ) :
    exp (-y) ≤ n ! / y ^ n := by
  rw [exp_neg, ← inv_div]
  exact inv_anti₀ (by positivity) (pow_div_factorial_le_exp y hy.le n)

/-- `nⁿ ≤ n! eⁿ` for every natural `n`: the term `nⁿ / n!` of the exponential series of
`exp n` is at most `exp n`. -/
theorem pow_le_factorial_mul_exp_one_pow (n : ℕ) : (n : ℝ) ^ n ≤ n ! * exp 1 ^ n := by
  have h := pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rwa [div_le_iff₀ (by positivity), ← exp_one_pow, mul_comm] at h

/-- `(2n - 1)ⁿ ≤ n! (2e)ⁿ` for every natural `n`, from `(2n - 1)ⁿ ≤ 2ⁿ nⁿ` and `nⁿ ≤ n! eⁿ`. -/
theorem two_mul_sub_one_pow_le_factorial_mul_two_mul_exp_one_pow (n : ℕ) :
    (2 * n - 1 : ℝ) ^ n ≤ n ! * (2 * exp 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (2 * n - 1 : ℝ) ^ n ≤ (2 * n : ℝ) ^ n := by gcongr <;> linarith
    _ = 2 ^ n * (n : ℝ) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (n ! * exp 1 ^ n) := by grw [pow_le_factorial_mul_exp_one_pow n]
    _ = n ! * (2 * exp 1) ^ n := by ring

/-- **The optimal-truncation estimate**: for `s ≥ 0`, `A, r ≥ 0` and `N` with
`N^s · e A r ≤ 1`, `A^N (N!)^s r^N ≤ e^(−N)`, because `(N!)^s ≤ (N^s)^N` and `A N^s r ≤ 1/e`. -/
theorem pow_mul_factorial_rpow_mul_pow_le_exp {s A r : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hr : 0 ≤ r)
    {N : ℕ} (hN : (N : ℝ) ^ s * (Real.exp 1 * A * r) ≤ 1) :
    A ^ N * (N ! : ℝ) ^ s * r ^ N ≤ Real.exp (-N) := by
  -- `(N!)^s ≤ (N^s)^N`, from `N! ≤ N^N`
  have hfac : ((N ! : ℕ) : ℝ) ^ s ≤ ((N : ℝ) ^ s) ^ N := by
    rw [Real.rpow_pow_comm (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le_pow N) hs
  have hle : A * (N : ℝ) ^ s * r ≤ Real.exp (-1) := by
    have he := Real.exp_pos 1
    calc A * (N : ℝ) ^ s * r = (N : ℝ) ^ s * (Real.exp 1 * A * r) / Real.exp 1 := by
          field_simp
      _ ≤ 1 / Real.exp 1 := div_le_div_of_nonneg_right hN he.le
      _ = Real.exp (-1) := by rw [Real.exp_neg, one_div]
  calc A ^ N * ((N ! : ℕ) : ℝ) ^ s * r ^ N ≤ A ^ N * ((N : ℝ) ^ s) ^ N * r ^ N := by gcongr
    _ = (A * (N : ℝ) ^ s * r) ^ N := by ring
    _ ≤ Real.exp (-1) ^ N := pow_le_pow_left₀ (by positivity) hle N
    _ = Real.exp (-N) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **The flatness estimate**: for `s > 0`, `A > 0` and every `N`,
`exp(−A exp(−x/s)) ≤ (N!)^s ((s/A)^s)^N exp(N x)`, from `y^N/N! ≤ e^y` at
`y = (A/s) exp(−x/s)`. -/
theorem exp_neg_mul_le_factorial_rpow_mul {s A : ℝ} (hs : 0 < s) (hA : 0 < A) (N : ℕ) (x : ℝ) :
    Real.exp (-A * Real.exp (-(1 / s) * x)) ≤
      (N ! : ℝ) ^ s * ((s / A) ^ s) ^ N * Real.exp (N * x) := by
  set y := A / s * Real.exp (-(1 / s) * x) with hy
  have hy0 : 0 < y := by positivity
  -- `exp(−A u) = exp(−y)^s` and `exp(−y) ≤ N!/y^N`
  have h1 : Real.exp (-A * Real.exp (-(1 / s) * x)) = Real.exp (-y) ^ s := by
    rw [← Real.exp_mul, hy]; congr 1; field_simp
  have h2 : Real.exp (-y) ≤ (N ! : ℝ) / y ^ N := exp_neg_le_factorial_div_pow hy0 N
  -- `y^s = (A/s)^s exp(−x)`
  have h3 : y ^ s = (A / s) ^ s * Real.exp (-x) := by
    rw [hy, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; field_simp
  rw [h1]
  calc Real.exp (-y) ^ s ≤ ((N ! : ℝ) / y ^ N) ^ s :=
        Real.rpow_le_rpow (Real.exp_pos _).le h2 hs.le
    _ = (N ! : ℝ) ^ s / (y ^ s) ^ N := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_pow_comm hy0.le]
    _ = (N ! : ℝ) ^ s * ((s / A) ^ s) ^ N * Real.exp (N * x) := by
        have hu : (A / s) ^ s * Real.exp (-x) = ((s / A) ^ s * Real.exp x)⁻¹ := by
          rw [mul_inv, Real.exp_neg, ← Real.inv_rpow (by positivity), inv_div]
        -- dividing by the `N`th power of an inverse is multiplying by the `N`th power
        rw [h3, hu, inv_pow, div_inv_eq_mul, Real.exp_natCast_mul]
        ring

/-- For `0 < δ` and `|t - t₀| ≤ δ`, `|b * exp (a + t * b)|` is at most `δ⁻¹` times the sum of
`exp (a + (t₀ + 2 * δ) * b)` and `exp (a + (t₀ - 2 * δ) * b)`. This bound, uniform in `t` near
`t₀`, dominates the `t`-derivative of `exp (a + t * b)` when differentiating under an integral. -/
theorem abs_mul_exp_add_mul_le {a b t t₀ δ : ℝ} (hδ : 0 < δ) (ht : |t - t₀| ≤ δ) :
    |b * exp (a + t * b)| ≤ δ⁻¹ * (exp (a + (t₀ + 2 * δ) * b) + exp (a + (t₀ - 2 * δ) * b)) := by
  -- The bound `|b| ≤ δ⁻¹ exp (δ |b|)` gives `|b e^(a + t b)| ≤ δ⁻¹ e^(a + t₀ b) e^|2 δ b|`, and
  -- `e^|x| ≤ e^x + e^(-x)`.
  have hv1 : |b| ≤ δ⁻¹ * exp (δ * |b|) := le_inv_mul_exp |b| hδ
  have htv : t * b ≤ t₀ * b + δ * |b| := by
    have : (t - t₀) * b ≤ δ * |b| := by
      calc (t - t₀) * b ≤ |(t - t₀) * b| := le_abs_self _
        _ = |t - t₀| * |b| := abs_mul _ _
        _ ≤ δ * |b| := by gcongr
    linarith
  rw [abs_mul, abs_exp]
  calc |b| * exp (a + t * b)
      ≤ δ⁻¹ * exp (δ * |b|) * exp (a + t * b) := by gcongr
    _ = δ⁻¹ * exp (a + t * b + δ * |b|) := by
      rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ δ⁻¹ * exp (a + t₀ * b + 2 * δ * |b|) := by
      gcongr δ⁻¹ * exp ?_
      linarith
    _ = δ⁻¹ * (exp (a + t₀ * b) * exp |2 * δ * b|) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ), ← exp_add]
    _ ≤ δ⁻¹ * (exp (a + t₀ * b) * (exp (2 * δ * b) + exp (-(2 * δ * b)))) := by
      gcongr
      exact exp_abs_le _
    _ = _ := by
      rw [mul_add, ← exp_add, ← exp_add]
      ring_nf

/-- For `0 ≤ σ` and `0 < c`, the function `x ↦ x ^ σ exp (-c x)` is bounded on `x ≥ 0`. Its maximum
is computed in `TauCeti.isGreatest_rpow_mul_exp_neg_mul`. -/
theorem exists_rpow_mul_exp_neg_mul_le {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) :
    ∃ M, 0 ≤ M ∧ ∀ x, 0 ≤ x → x ^ σ * exp (-(c * x)) ≤ M :=
  ⟨(σ / (exp 1 * c)) ^ σ, by positivity, fun _ hx ↦ rpow_mul_exp_neg_mul_le hc hσ hx⟩

/-- For `0 < c` and `0 < x₀`, the function `x ↦ x ^ σ exp (-c x)` is bounded on `x ≥ x₀`, for every
real exponent `σ`. For `0 ≤ σ` it is bounded on `x ≥ 0`, by
`TauCeti.exists_rpow_mul_exp_neg_mul_le`. -/
theorem exists_rpow_mul_exp_neg_mul_le_of_le (σ : ℝ) {c x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀) :
    ∃ M, 0 ≤ M ∧ ∀ x, x₀ ≤ x → x ^ σ * exp (-(c * x)) ≤ M := by
  rcases le_total 0 σ with hσ | hσ
  · obtain ⟨M, hM₀, hM⟩ := exists_rpow_mul_exp_neg_mul_le hσ hc
    exact ⟨M, hM₀, fun x hx ↦ hM x (hx₀.le.trans hx)⟩
  · refine ⟨x₀ ^ σ, by positivity, fun x hx ↦ ?_⟩
    have hx' : 0 < x := hx₀.trans_le hx
    calc x ^ σ * exp (-(c * x)) ≤ x ^ σ :=
          mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      _ ≤ x₀ ^ σ := rpow_le_rpow_of_nonpos hx₀ hx hσ

/-- `|exp t - 1| ≤ |t| exp |t|` for every real `t`, a global form of the mean value inequality for
the exponential. -/
theorem abs_exp_sub_one_le_mul_exp_abs (t : ℝ) : |exp t - 1| ≤ |t| * exp |t| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (t : ℂ) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h
  rwa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- The exponential expands distances on `[-M, ∞)` by at least `exp (-M)`:
`exp (-M) |a - b| ≤ |exp a - exp b|` for `a, b ≥ -M`. -/
theorem exp_neg_mul_abs_sub_le_abs_exp_sub_exp {M a b : ℝ} (ha : -M ≤ a) (hb : -M ≤ b) :
    exp (-M) * |a - b| ≤ |exp a - exp b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm a, abs_sub_comm (exp a)]
    exact this hb ha (le_of_not_ge hab)
  -- `exp a - exp b = exp b (exp (a - b) - 1) ≥ exp b (a - b) ≥ exp (-M) (a - b) ≥ 0`.
  have h1 : exp b * (a - b) ≤ exp a - exp b := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_pos b).le
    rw [← exp_add, add_sub_cancel] at h
    linarith
  have h2 : exp (-M) * (a - b) ≤ exp b * (a - b) :=
    mul_le_mul_of_nonneg_right (exp_le_exp.2 hb) (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ a - b),
    abs_of_nonneg (by linarith [mul_nonneg (exp_pos (-M)).le (by linarith : 0 ≤ a - b)])]
  linarith

/-- **The difference quotient of `κ exp`.** If `c² ≤ κ exp a` and `c² ≤ κ exp b`, then
`κ (exp a - exp b) = V (a - b)` for some `V ≥ c²`. -/
theorem exists_le_and_mul_sub_eq_mul_exp_sub_exp {κ c a b : ℝ} (ha : c ^ 2 ≤ κ * exp a)
    (hb : c ^ 2 ≤ κ * exp b) :
    ∃ V, c ^ 2 ≤ V ∧ V * (a - b) = κ * (exp a - exp b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨c ^ 2, le_rfl, by simp⟩
  refine ⟨κ * ((exp a - exp b) / (a - b)), ?_, by field_simp [sub_ne_zero.2 hab]⟩
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((sq_nonneg c).trans ha) (exp_pos _)
  -- The quotient lies above the smaller of `exp a` and `exp b`.
  have hq := Real.le_sub_div_log_sub_log (exp_pos a) (exp_pos b)
    (min_le_left (exp a) (exp b)) (min_le_right _ _)
    (by rwa [log_exp, log_exp, sub_ne_zero])
  rw [log_exp, log_exp] at hq
  calc c ^ 2 ≤ κ * min (exp a) (exp b) := by
        rw [mul_min_of_nonneg _ _ hκ]
        exact le_min ha hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hκ

/-- **The difference quotient of `κ exp` along two functions.** If `c² ≤ κ exp (ℓ₁ x)` and
`c² ≤ κ exp (ℓ₂ x)` on a set `S`, then some function `V` satisfies `c² ≤ V x` and
`κ (exp (ℓ₁ x) - exp (ℓ₂ x)) = V x (ℓ₁ x - ℓ₂ x)` on `S`. This is the pointwise
`TauCeti.exists_le_and_mul_sub_eq_mul_exp_sub_exp`, chosen at every point of `S`. -/
theorem exists_forall_le_and_mul_sub_eq_mul_exp_sub_exp {α : Type*} {S : Set α} {ℓ₁ ℓ₂ : α → ℝ}
    {κ c : ℝ} (hc₁ : ∀ x ∈ S, c ^ 2 ≤ κ * exp (ℓ₁ x)) (hc₂ : ∀ x ∈ S, c ^ 2 ≤ κ * exp (ℓ₂ x)) :
    ∃ V : α → ℝ, ∀ x ∈ S, c ^ 2 ≤ V x ∧ V x * (ℓ₁ x - ℓ₂ x) = κ * (exp (ℓ₁ x) - exp (ℓ₂ x)) := by
  have hV (x : α) : ∃ V, x ∈ S → c ^ 2 ≤ V ∧
      V * (ℓ₁ x - ℓ₂ x) = κ * (exp (ℓ₁ x) - exp (ℓ₂ x)) := by
    by_cases hx : x ∈ S
    · obtain ⟨V, hV⟩ := exists_le_and_mul_sub_eq_mul_exp_sub_exp (hc₁ x hx) (hc₂ x hx)
      exact ⟨V, fun _ ↦ hV⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose V hV using hV
  exact ⟨V, hV⟩

/-- If `|t| ≤ a` and `|t| ≤ b`, then `|exp t - 1| ≤ a exp b`. This decouples the linear error scale
`a` from a coarser uniform bound `b` inside the exponential factor. -/
theorem abs_exp_sub_one_le_mul_exp {t a b : ℝ} (hta : |t| ≤ a) (htb : |t| ≤ b) :
    |exp t - 1| ≤ a * exp b :=
  (abs_exp_sub_one_le_mul_exp_abs t).trans <|
    mul_le_mul hta (exp_le_exp.mpr htb) (exp_nonneg _) ((abs_nonneg t).trans hta)

/-- Comparison of two weighted values: if `|a - b| ≤ s` and `|a - b| ≤ D`, then
`|exp a * u - exp b * v| ≤ exp a * (|u - v| + s * exp D * |v|)`. As in
`abs_exp_sub_one_le_mul_exp`, the linear error scale `s` is separate from the coarser uniform
bound `D` inside the exponential factor. -/
theorem abs_exp_mul_sub_exp_mul_le {a b u v s D : ℝ} (hs : |a - b| ≤ s) (hD : |a - b| ≤ D) :
    |exp a * u - exp b * v| ≤ exp a * (|u - v| + s * exp D * |v|) := by
  rw [abs_sub_comm] at hs hD
  have key : exp a * u - exp b * v = exp a * ((u - v) - (exp (b - a) - 1) * v) := by
    rw [exp_sub]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (exp_pos a)]
  gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  gcongr
  exact abs_exp_sub_one_le_mul_exp hs hD

/-- `(exp t - 1)² ≤ 2 t² cosh (2t)` for every real `t`. The right-hand side is the power series
`∑ 2 · 4ⁿ t ^ (2n + 2) / (2n)!`, so this bounds `(exp t - 1)²` by a series of even powers. -/
theorem exp_sub_one_sq_le_two_mul_sq_mul_cosh (t : ℝ) :
    (exp t - 1) ^ 2 ≤ 2 * t ^ 2 * cosh (2 * t) := by
  have h1 := abs_exp_sub_one_le_mul_exp_abs t
  have h2 : exp (2 * |t|) ≤ 2 * cosh (2 * t) := by
    have h := exp_abs_le (2 * t)
    rw [abs_mul, abs_two] at h
    rw [cosh_eq]
    linarith
  calc (exp t - 1) ^ 2 = |exp t - 1| ^ 2 := (sq_abs _).symm
    _ ≤ (|t| * exp |t|) ^ 2 := by gcongr
    _ = t ^ 2 * exp (2 * |t|) := by
        rw [mul_pow, sq_abs, ← exp_natCast_mul]; push_cast; ring_nf
    _ ≤ t ^ 2 * (2 * cosh (2 * t)) := by gcongr
    _ = 2 * t ^ 2 * cosh (2 * t) := by ring

/-- `2 exp (-3π/4)` is less than `1/4`, bounding the base of the Gaussian lattice tail estimate. -/
theorem two_mul_exp_neg_three_pi_div_four_lt_one_div_four :
    2 * exp (-3 * π / 4) < 1 / 4 := by
  have hlog : 3 * log 2 < 3 * π / 4 := by
    linarith [log_two_lt_d9, pi_gt_three]
  rw [neg_mul, neg_div, exp_neg, mul_inv_lt_iff₀ (exp_pos _)]
  have he : exp (3 * log 2) = 8 := by
    simpa only [Nat.cast_ofNat, exp_log (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using exp_natCast_mul 3 (log 2)
  linarith [exp_lt_exp.mpr hlog]

/-- `2 exp (2π)` is at least `14`. -/
theorem fourteen_le_two_mul_exp_two_pi : 14 ≤ 2 * exp (2 * π) := by
  nlinarith [quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * π), two_le_pi]

/-- `2 exp (2π s) + 1 ≤ 2 exp (2π (s + 1))` for `s ≥ -1`. -/
theorem two_mul_exp_two_pi_mul_add_one_le (s : ℝ) (hs : -1 ≤ s) :
    2 * exp (2 * π * s) + 1 ≤ 2 * exp (2 * π * (s + 1)) := by
  have h₁ := fourteen_le_two_mul_exp_two_pi
  have h₂ : exp (-(2 * π)) ≤ exp (2 * π * s) := exp_le_exp.2 (by nlinarith [pi_pos])
  have h₃ : 1 ≤ exp (2 * π) * exp (-(2 * π)) := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [mul_add, mul_one, exp_add]
  nlinarith [exp_pos (2 * π * s), exp_pos (2 * π), exp_pos (-(2 * π)),
    mul_le_mul_of_nonneg_left h₂ (exp_pos (2 * π)).le]

/-- The exponential `exp (-t)` has absolute value at most `1` for `0 ≤ t`. -/
theorem abs_exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : |exp (-t)| ≤ 1 := by
  simpa only [abs_exp, exp_le_one_iff, neg_nonpos] using ht

/-- The square root `√(1 - exp t)` has absolute value at most `1`. -/
theorem abs_sqrt_one_sub_exp_le_one (t : ℝ) : |√(1 - exp t)| ≤ 1 := by
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_one.2 (sub_le_self _ (exp_pos t).le)

/-- On `(-∞, M]`, the real exponential is `exp M`-Lipschitz: for `a ≤ M` and `b ≤ M`,
`|exp a - exp b| ≤ exp M * |a - b|`. -/
theorem _root_.Real.abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |exp a - exp b| ≤ exp M * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 hba)), abs_of_nonneg (sub_nonneg.2 hba)]
  have h1 : 1 - exp (b - a) ≤ a - b := by linarith [add_one_le_exp (b - a)]
  have h2 : exp a - exp b = exp a * (1 - exp (b - a)) := by
    rw [mul_sub, mul_one, ← exp_add, add_sub_cancel]
  rw [h2]
  exact (mul_le_mul_of_nonneg_left h1 (exp_pos a).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 ha) (sub_nonneg.2 hba))

/-- **Products stopped below a level.** Let `0 ≤ a j ≤ A` for `j < K`, and suppose the partial
sum `∑_{i < j} a i` is at most `c` before every nonzero `a j`. Then
`∏_{j < K} (1 + a j) ≤ exp c * (1 + A)`: the factors before the last nonzero one contribute at
most `exp c`, and the last one at most `1 + A`. -/
theorem prod_range_one_add_le_exp_mul_one_add {a : ℕ → ℝ} {c A : ℝ} {K : ℕ} (hc : 0 ≤ c)
    (hA : 0 ≤ A) (ha : ∀ j < K, 0 ≤ a j) (haA : ∀ j < K, a j ≤ A)
    (hstop : ∀ j < K, a j ≠ 0 → ∑ i ∈ Finset.range j, a i ≤ c) :
    ∏ j ∈ Finset.range K, (1 + a j) ≤ exp c * (1 + A) := by
  induction K with
  | zero => simpa using one_le_mul_of_one_le_of_one_le (one_le_exp hc) (by linarith)
  | succ K ih =>
    rw [Finset.prod_range_succ]
    by_cases h0 : a K = 0
    · rw [h0, add_zero, mul_one]
      exact ih (fun j hj ↦ ha j (by omega)) (fun j hj ↦ haA j (by omega))
        (fun j hj ↦ hstop j (by omega))
    have hprod : ∏ j ∈ Finset.range K, (1 + a j) ≤ exp (∑ i ∈ Finset.range K, a i) := by
      rw [exp_sum]
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) fun j _ ↦ ?_
      · linarith [ha j (by have := Finset.mem_range.1 hj; omega)]
      · linarith [add_one_le_exp (a j)]
    calc (∏ j ∈ Finset.range K, (1 + a j)) * (1 + a K)
        ≤ exp (∑ i ∈ Finset.range K, a i) * (1 + A) :=
          mul_le_mul hprod (by linarith [haA K (by omega)]) (by linarith [ha K (by omega)])
            (exp_pos _).le
      _ ≤ exp c * (1 + A) := by
          gcongr
          exact hstop K (by omega) h0

/-- For `0 < a` and `0 ≤ t`, `t ^ m * exp (-a * t) ≤ m! / a ^ m`. -/
theorem pow_mul_exp_neg_mul_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (m : ℕ) :
    t ^ m * exp (-a * t) ≤ (m ! : ℝ) / a ^ m := by
  have h := pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) m
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.2 m.factorial_pos)] at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos ha m)]
  linarith

/-- The Gamma kernel, in the coordinate `t = a u / k`, is bounded by
`a⁻ᵏ (t exp (1 - t))^k`. For `k = 0` the bound is `1`. -/
theorem pow_mul_exp_neg_mul_div_factorial_le_profile {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (k : ℕ) :
    u ^ k * exp (-(a * u)) / (k ! : ℝ) ≤
      (a ^ k)⁻¹ * (a * u / k * exp (1 - a * u / k)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hu))
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let t : ℝ := a * u / k
  have ht : t * k = a * u := div_mul_cancel₀ _ hkR.ne'
  have hexp : exp (1 - t) ^ k * exp (-(k : ℝ)) = exp (-(a * u)) := by
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    linear_combination -ht
  have hpow : t ^ k * (k : ℝ) ^ k = a ^ k * u ^ k := by
    rw [← mul_pow, ht, mul_pow]
  -- Separate the value at the mode from the factor that depends on the rescaled coordinate.
  have hmode : (k : ℝ) ^ k * exp (-(k : ℝ)) / (k ! : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    simpa using pow_mul_exp_neg_mul_le (a := 1) one_pos hkR.le k
  calc
    _ = (a ^ k)⁻¹ * (t * exp (1 - t)) ^ k * ((k : ℝ) ^ k * exp (-(k : ℝ)) / (k ! : ℝ)) := by
      symm
      rw [mul_pow]
      calc
        _ = (a ^ k)⁻¹ * (t ^ k * (k : ℝ) ^ k) * (exp (1 - t) ^ k * exp (-(k : ℝ))) /
            (k ! : ℝ) := by ring
        _ = _ := by rw [hpow, hexp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    _ ≤ (a ^ k)⁻¹ * (t * exp (1 - t)) ^ k := mul_le_of_le_one_right (by positivity) hmode

/-- For `0 ≤ u ≤ 1` and `0 ≤ t`, the factor `exp (-(u t)) * (u ^ k / k!)` is at most `1`. -/
theorem exp_neg_mul_mul_pow_div_factorial_le_one {u t : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (ht : 0 ≤ t) (k : ℕ) : exp (-(u * t)) * (u ^ k / k !) ≤ 1 := by
  have hw : u ^ k / k ! ≤ 1 :=
    (div_nat_le_self_of_nonneg (pow_nonneg hu₀ k) k !).trans (pow_le_one₀ hu₀ hu₁)
  calc exp (-(u * t)) * (u ^ k / k !) ≤ 1 * 1 :=
        mul_le_mul (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu₀ ht))) hw (by positivity)
          zero_le_one
    _ = 1 := one_mul 1

/-- For `0 < a` and `-1 ≤ t`, `(1 + t) ^ n * exp (-a * t) ≤ n! * exp a / a ^ n`. -/
theorem one_add_pow_mul_exp_neg_mul_le {a t : ℝ} (ha : 0 < a) (ht : -1 ≤ t) (n : ℕ) :
    (1 + t) ^ n * exp (-a * t) ≤ (n ! : ℝ) * exp a / a ^ n := by
  have h := mul_le_mul_of_nonneg_right
    (pow_mul_exp_neg_mul_le ha (t := 1 + t) (by linarith) n) (exp_pos a).le
  rwa [mul_add, mul_one, add_comm (-a), exp_add, mul_assoc, mul_assoc, ← exp_add,
    neg_add_cancel, exp_zero, mul_one, div_mul_eq_mul_div] at h

/-- For `0 < a`, any `b : ℝ`, and `-1 ≤ t`, `(1 + t) ^ n * exp (-(a + b) * t)` is bounded by
`((n ! * exp a) / a ^ n) * exp (-b * t)`. -/
theorem one_add_pow_mul_exp_neg_add_mul_le {a b t : ℝ} (ha : 0 < a) (ht : -1 ≤ t) (n : ℕ) :
    (1 + t) ^ n * exp (-(a + b) * t) ≤ ((n ! : ℝ) * exp a / a ^ n) * exp (-b * t) := by
  rw [neg_add, add_mul, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_neg_mul_le ha ht n) (exp_pos _).le

/-- For `0 < a`, `0 < y`, and `m : ℕ`, the symmetric Laurent weight `(y ^ m)⁻¹ + y ^ m` against
the exponential barrier `exp (-a * ((y - 1) ^ 2 / y))` is uniformly bounded by
`2 * max (m! / (a / 4) ^ m) (2 ^ m)`. -/
theorem inv_pow_add_pow_mul_exp_neg_mul_sub_one_sq_div_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (m : ℕ) :
    ((y ^ m)⁻¹ + y ^ m) * exp (-a * ((y - 1) ^ 2 / y)) ≤
      2 * max ((m ! : ℝ) / (a / 4) ^ m) (2 ^ m) := by
  have hge2 : ∀ {t : ℝ}, 2 ≤ t →
      ((t ^ m)⁻¹ + t ^ m) * exp (-a * ((t - 1) ^ 2 / t)) ≤
        2 * max ((m ! : ℝ) / (a / 4) ^ m) (2 ^ m) := fun {t} ht => by
    have ht0 : 0 < t := by linarith
    have htm : (t ^ m)⁻¹ + t ^ m ≤ 2 * t ^ m := by
      have h1 : 1 ≤ t ^ m := one_le_pow₀ (by linarith)
      linarith [inv_le_one_of_one_le₀ h1]
    have hquad : t / 4 ≤ (t - 1) ^ 2 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      nlinarith [mul_nonneg (a := 3 * t - 2) (b := t - 2) (by linarith) (by linarith)]
    have hexp : exp (-a * ((t - 1) ^ 2 / t)) ≤ exp (-(a / 4) * t) :=
      exp_le_exp.mpr (by nlinarith)
    calc ((t ^ m)⁻¹ + t ^ m) * exp (-a * ((t - 1) ^ 2 / t))
        ≤ (2 * t ^ m) * exp (-(a / 4) * t) := mul_le_mul htm hexp (by positivity) (by positivity)
      _ = 2 * (t ^ m * exp (-(a / 4) * t)) := by ring
      _ ≤ 2 * ((m ! : ℝ) / (a / 4) ^ m) :=
          mul_le_mul_of_nonneg_left (pow_mul_exp_neg_mul_le (by positivity) ht0.le m) two_pos.le
      _ ≤ 2 * max ((m ! : ℝ) / (a / 4) ^ m) (2 ^ m) := by gcongr; exact le_max_left _ _
  rcases le_or_gt 2 y with hy2 | hy2
  · exact hge2 hy2
  · rcases le_or_gt y (1 / 2) with hy_half | hy_half
    · have hsymm_pow : ((y⁻¹) ^ m)⁻¹ + (y⁻¹) ^ m = (y ^ m)⁻¹ + y ^ m := by
        rw [inv_pow, inv_inv, add_comm]
      have hsymm_quad : (y⁻¹ - 1) ^ 2 / y⁻¹ = (y - 1) ^ 2 / y := by field_simp [hy.ne']; ring
      rw [← hsymm_pow, ← hsymm_quad]
      exact hge2 ((le_inv_comm₀ two_pos hy).mpr (by linarith))
    · have hym : (y ^ m)⁻¹ + y ^ m ≤ 2 * 2 ^ m := by
        have h1 : (y ^ m)⁻¹ ≤ 2 ^ m := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hy two_pos).mpr (by linarith)) m
        linarith [pow_le_pow_left₀ hy.le hy2.le m]
      have hexp1 : exp (-a * ((y - 1) ^ 2 / y)) ≤ 1 := exp_le_one_iff.mpr <| by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg ha.le (div_nonneg (sq_nonneg _) hy.le))
      calc ((y ^ m)⁻¹ + y ^ m) * exp (-a * ((y - 1) ^ 2 / y))
          ≤ (2 * 2 ^ m) * 1 := mul_le_mul hym hexp1 (by positivity) (by positivity)
        _ ≤ 2 * max ((m ! : ℝ) / (a / 4) ^ m) (2 ^ m) := by
            rw [mul_one]; gcongr; exact le_max_right _ _

/-- For `0 < δ ≤ r`, `x e^{-r x} ≤ (2 / δ) e^{-(δ / 2) x}`, since `y ≤ e^y`: the weight
`x e^{-r x}` is dominated uniformly in `r ≥ δ` by a single exponential, decaying as `x → ∞`. -/
theorem exp_neg_mul_mul_le {r δ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) (x : ℝ) :
    exp (-(r * x)) * x ≤ 2 / δ * exp (-(δ / 2 * x)) := by
  rcases lt_or_ge x 0 with hx | hx
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hx.le).trans (by positivity)
  have hy := add_one_le_exp (δ / 2 * x)
  have h1 : exp (-(r * x)) ≤ exp (-(δ / 2 * x)) * exp (-(δ / 2 * x)) := by
    rw [← exp_add]
    gcongr
    nlinarith
  have h2 : exp (-(δ / 2 * x)) * x ≤ 2 / δ := by
    rw [le_div_iff₀ hδ, exp_neg, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
    nlinarith
  calc _ ≤ exp (-(δ / 2 * x)) * exp (-(δ / 2 * x)) * x := by gcongr
    _ ≤ _ := by rw [mul_assoc, mul_comm]; gcongr

/-- Raising the damping rate from `σ` to `x ≥ σ` multiplies by `e^{-(x-σ)t}`, which is at most
`e^{-(x-σ)δ}` for `t ≥ δ`. -/
theorem exp_neg_sub_mul_le_of_le {σ x δ t : ℝ} (hx : σ ≤ x) (ht : δ ≤ t) :
    exp (-(x - σ) * t) ≤ exp (-(x - σ) * δ) :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))

/-- A natural power of a nonnegative real number is at most the exponential of the exponent
times the base: `x ^ k ≤ exp (k x)` for `0 ≤ x`, since `x ≤ x + 1 ≤ exp x`. -/
theorem _root_.Real.pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : x ^ k ≤ exp (k * x) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp x]) k

/-- A natural power with base at least `exp 1` bounds `exp y` whenever `y` is at most the
exponent of the power. -/
theorem _root_.Real.exp_le_pow_of_exp_one_le {x y : ℝ} {n : ℕ} (hx : exp 1 ≤ x) (hy : y ≤ n) :
    exp y ≤ x ^ n := by
  calc
    exp y ≤ exp n := exp_le_exp.mpr hy
    _ = exp 1 ^ n := by rw [← exp_natCast_mul, mul_one]
    _ ≤ x ^ n := pow_le_pow_left₀ (exp_nonneg _) hx _

/-- Comparison of two geometric rates against exponential factors: for `0 < s` and `0 ≤ d`, if
`k (s / d - 1) + t ≤ c` then `exp t / d ^ k ≤ exp c / s ^ k`. For `0 < d` it follows from
`(s / d) ^ k ≤ exp (k (s / d - 1))`, that is from `x ≤ exp (x - 1)`; at `d = 0` the left side is
`0` unless `k = 0`, when the hypothesis reads `t ≤ c`. -/
theorem exp_div_pow_le_exp_div_pow {s d t c : ℝ} (k : ℕ) (hs : 0 < s) (hd : 0 ≤ d)
    (h : k * (s / d - 1) + t ≤ c) : exp t / d ^ k ≤ exp c / s ^ k := by
  rcases hd.eq_or_lt with rfl | hd
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h
    · rw [zero_pow hk.ne', div_zero]
      positivity
  have hx : s ^ k ≤ exp (k * (s / d - 1)) * d ^ k := by
    rw [← div_le_iff₀ (by positivity), ← div_pow, exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (s / d - 1)]) k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc exp t * s ^ k ≤ exp t * (exp (k * (s / d - 1)) * d ^ k) := by gcongr
    _ = exp (t + k * (s / d - 1)) * d ^ k := by rw [exp_add]; ring
    _ ≤ exp c * d ^ k := by gcongr; linarith

/-- `1 + a x ≤ (1 + a) exp (a (x - 1))` for every real `a` and `x ≥ 1`. -/
theorem one_add_mul_le_one_add_mul_exp_mul_sub_one {a x : ℝ} (hx : 1 ≤ x) :
    1 + a * x ≤ (1 + a) * Real.exp (a * (x - 1)) := by
  rcases le_or_gt (-1) a with ha | ha
  · have h := Real.add_one_le_exp (a * (x - 1))
    nlinarith [mul_le_mul_of_nonneg_left h (neg_le_iff_add_nonneg'.1 ha),
      mul_nonneg (sq_nonneg a) (sub_nonneg.2 hx)]
  · have h : Real.exp (a * (x - 1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 hx))
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 1 + a ≤ 0) (sub_nonpos.2 h)]

/-- `(1 - x)⁻¹ ≤ (1 + x) exp (t² / (1 - t²))` for `0 ≤ x ≤ t < 1`. -/
theorem inv_one_sub_le_one_add_mul_exp_sq_div_one_sub_sq {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (ht : t < 1) : (1 - x)⁻¹ ≤ (1 + x) * Real.exp (t ^ 2 / (1 - t ^ 2)) := by
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hexp := Real.add_one_le_exp (t ^ 2 / (1 - t ^ 2))
  have hfrac : t ^ 2 / (1 - t ^ 2) + 1 = (1 - t ^ 2)⁻¹ := by field_simp; ring
  rw [hfrac] at hexp
  calc (1 - x)⁻¹ = (1 + x) * (1 - x ^ 2)⁻¹ := by field_simp [(by linarith : (1 : ℝ) - x ≠ 0)]; ring
    _ ≤ (1 + x) * (1 - t ^ 2)⁻¹ := by gcongr
    _ ≤ (1 + x) * Real.exp (t ^ 2 / (1 - t ^ 2)) := by gcongr

/-- Product bound for two nonnegative quantities bounded by polynomial–exponential profiles
`C * (1 + |y|) ^ R * exp (α * |y|)` with signed rates `α₁` and `α₂`. -/
theorem mul_le_mul_one_add_abs_rpow_mul_exp {x₁ x₂ C₁ R₁ α₁ C₂ R₂ α₂ y : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (h₁ : x₁ ≤ C₁ * (1 + |y|) ^ R₁ * Real.exp (α₁ * |y|))
    (h₂ : x₂ ≤ C₂ * (1 + |y|) ^ R₂ * Real.exp (α₂ * |y|)) :
    x₁ * x₂ ≤ C₁ * C₂ * (1 + |y|) ^ (R₁ + R₂) * Real.exp ((α₁ + α₂) * |y|) := by
  have h1y : 0 < 1 + |y| := by positivity
  calc x₁ * x₂
      ≤ (C₁ * (1 + |y|) ^ R₁ * Real.exp (α₁ * |y|)) *
          (C₂ * (1 + |y|) ^ R₂ * Real.exp (α₂ * |y|)) :=
        mul_le_mul h₁ h₂ hx₂ (hx₁.trans h₁)
    _ = C₁ * C₂ * ((1 + |y|) ^ R₁ * (1 + |y|) ^ R₂) *
          (Real.exp (α₁ * |y|) * Real.exp (α₂ * |y|)) := by ring
    _ = C₁ * C₂ * (1 + |y|) ^ (R₁ + R₂) * Real.exp ((α₁ + α₂) * |y|) := by
        rw [← Real.rpow_add h1y, ← Real.exp_add, ← add_mul]

/-- Changing the exponent of an exponential weight by at most `A` changes it by at most the factor
`exp (|c| A)`: `exp (c u) ≤ exp (|c| A) exp (c v)` for `|u - v| ≤ A`. -/
theorem exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le {c u v A : ℝ} (h : |u - v| ≤ A) :
    Real.exp (c * u) ≤ Real.exp (|c| * A) * Real.exp (c * v) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have := le_abs_self (c * (u - v))
  rw [abs_mul] at this
  nlinarith [abs_nonneg c]

/-- Shifting the argument by `a` with `|a| ≤ m` multiplies the weight
`(1 + |y|) ^ q * exp (c * |y|)` by at most `(1 + m) ^ |q| * exp (|c| * m)`. -/
theorem one_add_abs_add_rpow_mul_exp_le {a m : ℝ} (ham : |a| ≤ m) (q c y : ℝ) :
    (1 + |a + y|) ^ q * Real.exp (c * |a + y|) ≤
      (1 + m) ^ |q| * Real.exp (|c| * m) * (1 + |y|) ^ q * Real.exp (c * |y|) := by
  have hm : 0 ≤ m := (abs_nonneg a).trans ham
  have hrp : (1 + |a + y|) ^ q ≤ (1 + m) ^ |q| * (1 + |y|) ^ q := by
    have h := one_add_norm_add_rpow_le_mul q a y
    simp only [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg q)
  -- The exponents `|a + y|` and `|y|` differ by at most `|a| ≤ m`.
  have hexp : Real.exp (c * |a + y|) ≤ Real.exp (|c| * m) * Real.exp (c * |y|) :=
    exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le
      ((abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using ham))
  calc (1 + |a + y|) ^ q * Real.exp (c * |a + y|)
      ≤ ((1 + m) ^ |q| * (1 + |y|) ^ q) * (Real.exp (|c| * m) * Real.exp (c * |y|)) :=
        mul_le_mul hrp hexp (Real.exp_pos _).le (by positivity)
    _ = (1 + m) ^ |q| * Real.exp (|c| * m) * (1 + |y|) ^ q * Real.exp (c * |y|) := by ring

/-- At an affine height `y = a + d * t`, the weight `(1 + |y|) ^ K * exp (r * |y|)` is at most
`((1 + |a|) * (1 + |d|)) ^ K * exp (|r| * |a|)` times the weight
`(1 + |t|) ^ K * exp (r * |d| * |t|)`. -/
theorem one_add_abs_add_mul_pow_mul_exp_le (a d r t : ℝ) (K : ℕ) :
    (1 + |a + d * t|) ^ K * Real.exp (r * |a + d * t|) ≤
      ((1 + |a|) * (1 + |d|)) ^ K * Real.exp (|r| * |a|) * (1 + |t|) ^ K *
        Real.exp (r * |d| * |t|) := by
  -- The shift `a` costs the factor `(1 + |a|) ^ K * exp (|r| * |a|)`.
  have h := one_add_abs_add_rpow_mul_exp_le (le_refl |a|) K r (d * t)
  simp only [Nat.abs_cast, Real.rpow_natCast, abs_mul, ← mul_assoc] at h
  -- The slope `d` costs the factor `(1 + |d|) ^ K`.
  have hd : 1 + |d| * |t| ≤ (1 + |d|) * (1 + |t|) := by
    nlinarith [abs_nonneg d, abs_nonneg t]
  calc (1 + |a + d * t|) ^ K * Real.exp (r * |a + d * t|)
      ≤ (1 + |a|) ^ K * Real.exp (|r| * |a|) * (1 + |d| * |t|) ^ K *
          Real.exp (r * |d| * |t|) := h
    _ ≤ (1 + |a|) ^ K * Real.exp (|r| * |a|) * ((1 + |d|) * (1 + |t|)) ^ K *
          Real.exp (r * |d| * |t|) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The squared form of `exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le`, comparing the squared
weights that enter weighted `L²` norms: `exp (c u)² ≤ exp (|c| A)² exp (c v)²` for
`|u - v| ≤ A`. -/
theorem sq_exp_mul_le_of_abs_sub_le {c u v A : ℝ} (h : |u - v| ≤ A) :
    Real.exp (c * u) ^ 2 ≤ Real.exp (|c| * A) ^ 2 * Real.exp (c * v) ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le h) 2

/-- **Numerical exponential union bound.** If `cardI ≤ 2 ^ m` and `(m : ℝ) + q + 1 ≤ 2 * η ^ 2 * N`,
then `2 * (cardI : ℝ) * q * exp (-2 * (η * N) ^ 2 / N) < 1`. In probabilistic applications over at
most `2 ^ m` test sets and `q` colors on samples of size at most `N`, this yields a union bound at
deviation threshold `|η| * N`. -/
theorem two_mul_mul_exp_lt_of_le_two_pow {cardI q m : ℕ} {η N : ℝ}
    (hI : cardI ≤ 2 ^ m) (hN : (m : ℝ) + q + 1 ≤ 2 * η ^ 2 * N) :
    2 * (cardI : ℝ) * q * exp (-2 * (η * N) ^ 2 / N) < 1 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  have hN_pos : 0 < N := by
    by_contra! hN0
    have : 2 * η ^ 2 * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hN0
    linarith
  have hpow2 : (2 : ℝ) ^ (m + 1) ≤ exp ((m + 1 : ℕ) : ℝ) := by
    have h := Real.one_add_div_pow_le_exp (m := m + 1) (x := ((m + 1 : ℕ) : ℝ)) (by linarith)
    rwa [div_self (by positivity), one_add_one_eq_two] at h
  have hI1 : 2 * (cardI : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (by calc 2 * cardI ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hI
      _ = 2 ^ (m + 1) := by ring)
  have hqexp : (q : ℝ) < exp (q : ℝ) :=
    lt_of_lt_of_le (by linarith) (add_one_le_exp (q : ℝ))
  have hexp_eq : -2 * (η * N) ^ 2 / N = -(2 * η ^ 2 * N) := by
    field_simp [hN_pos.ne']
  rw [hexp_eq]
  calc 2 * (cardI : ℝ) * q * exp (-(2 * η ^ 2 * N))
      ≤ exp ((m + 1 : ℕ) : ℝ) * q * exp (-(2 * η ^ 2 * N)) := by
        gcongr; exact hI1.trans hpow2
    _ < exp ((m + 1 : ℕ) : ℝ) * exp (q : ℝ) * exp (-(2 * η ^ 2 * N)) := by gcongr
    _ = exp (((m + 1 : ℕ) : ℝ) + q - 2 * η ^ 2 * N) := by
        rw [← exp_add, ← exp_add, sub_eq_add_neg]
    _ ≤ exp 0 := exp_le_exp.2 (by push_cast; linarith)
    _ = 1 := exp_zero

end TauCeti

namespace Continuous

/-- **An exponential bound at `-∞` extends to a half-line.** If a continuous function `g` is
bounded by `C exp (μ s)` for all sufficiently negative `s`, with `μ ≥ 0`, then on every half-line
`s ≤ b` it is bounded by `C' exp (-μ |s|)` for some constant `C'`. -/
theorem exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atBot {g : ℝ → ℝ} (hg : Continuous g)
    {μ C : ℝ} (hμ : 0 ≤ μ) (h : ∀ᶠ s in atBot, g s ≤ C * exp (μ * s)) (b : ℝ) :
    ∃ C', ∀ s ≤ b, g s ≤ C' * exp (-(μ * |s|)) := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 h
  set T' : ℝ := min T 0
  -- On the compact interval `[T', b]` the function `g` is bounded, by `M`.
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := T') (b := b)).bddAbove_image hg.continuousOn
  set R : ℝ := max |T'| |b|
  refine ⟨max C (|M| * exp (μ * R)), fun s hs ↦ ?_⟩
  rcases le_or_gt s T' with hsT | hsT
  · -- Far out, the given bound is already of the required form.
    have hs0 : s ≤ 0 := hsT.trans (min_le_right _ _)
    have hexp : exp (μ * s) = exp (-(μ * |s|)) := by
      rw [abs_of_nonpos hs0]
      ring_nf
    calc g s ≤ C * exp (μ * s) := hT s (hsT.trans (min_le_left _ _))
      _ ≤ max C (|M| * exp (μ * R)) * exp (-(μ * |s|)) := by
          rw [hexp]
          gcongr
          exact le_max_left _ _
  · -- On the compact piece, `exp (-μ |s|)` is at least `exp (-μ R)`.
    have hsR : |s| ≤ R := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le T', le_max_left |T'| |b|]
      · linarith [le_abs_self b, le_max_right |T'| |b|]
    have hone : 1 ≤ exp (μ * R) * exp (-(μ * |s|)) := by
      rw [← exp_add, one_le_exp_iff]
      nlinarith
    calc g s ≤ M := hM ⟨s, ⟨hsT.le, hs⟩, rfl⟩
      _ ≤ |M| := le_abs_self M
      _ ≤ |M| * (exp (μ * R) * exp (-(μ * |s|))) :=
          le_mul_of_one_le_right (abs_nonneg M) hone
      _ = |M| * exp (μ * R) * exp (-(μ * |s|)) := by ring
      _ ≤ max C (|M| * exp (μ * R)) * exp (-(μ * |s|)) := by
          gcongr
          exact le_max_right _ _

/-- **An exponential bound at `+∞` extends to a half-line.** If a continuous function `g` is
bounded by `C exp (-μ s)` for all sufficiently large `s`, with `μ ≥ 0`, then on every half-line
`b ≤ s` it is bounded by `C' exp (-μ |s|)` for some constant `C'`. -/
theorem exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atTop {g : ℝ → ℝ} (hg : Continuous g)
    {μ C : ℝ} (hμ : 0 ≤ μ) (h : ∀ᶠ s in atTop, g s ≤ C * exp (-(μ * s))) (b : ℝ) :
    ∃ C', ∀ s, b ≤ s → g s ≤ C' * exp (-(μ * |s|)) := by
  have h' : ∀ᶠ s in atBot, g (-s) ≤ C * exp (μ * s) := by
    filter_upwards [tendsto_neg_atBot_atTop.eventually h] with s hs
    simpa using hs
  obtain ⟨C', hC'⟩ :=
    (hg.comp continuous_neg).exists_forall_le_mul_exp_neg_mul_abs_of_eventually_atBot hμ h' (-b)
  exact ⟨C', fun s hs ↦ by simpa using hC' (-s) (neg_le_neg hs)⟩

end Continuous
