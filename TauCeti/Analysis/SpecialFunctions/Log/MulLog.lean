/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Estimates for `x ↦ x * log x` and the logarithm

The function `x ↦ x * log x` of Mathlib's `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog` is
strictly convex on the nonnegative reals. This file records estimates about it that the
optimisation arguments over matrices and over measures use: the tangent line at a positive point
lies below the graph at every nonnegative point, the gap between the graph and that tangent line
is bounded below and above, and the loss of the function at a point that gives up a small amount
of its value is bounded by the tangent line. It also records the strong monotonicity of the
logarithm on `(0, M]` and of the exponential on `[log m, ∞)`, and that `x ↦ x * log x`, extended
to the whole line by Mathlib's convention `log x = log |x|`, satisfies Zygmund's condition: its
second differences are `O(|h|)`, although it is not Lipschitz near `0`.

## Main results

* `Real.mul_normalized_mul_log`: the `x log x` transform under nonzero scaling.
* `Real.mul_log_sub_mul_log_ge`: for `0 < a` and `0 ≤ u`,
  `u * log u - a * log a ≥ (u - a) * (log a + 1)`.
* `Real.sub_le_mul_log_sub_mul_log`: for `0 ≤ a, b` with `a = 0` whenever `b = 0`,
  `a - b ≤ a * log a - a * log b`, the scalar form of Klein's inequality.
* `Real.eq_of_mul_log_sub_mul_log_eq_sub`: equality holds there only for `a = b`.
* `Real.mul_log_le_mul_log_add`, `Real.mul_log_add_le_mul_log_add`: for `x, s ≥ 0`,
  `x * log x ≤ x * log (x + s) ≤ x * log x + s`.
* `Real.mul_negMulLog_div`, `Real.mul_log_div_nonneg`: `q * negMulLog (p / q) = p * log (q / p)`,
  and `0 ≤ p * log (q / p)` for `0 ≤ p ≤ q`, the terms of a conditional entropy.
* `Real.mul_sum_negMulLog_div`: for `rⱼ ≥ 0` summing to `p`,
  `p * ∑ⱼ negMulLog (rⱼ / p) = ∑ⱼ negMulLog rⱼ - negMulLog p`.
* `Real.sub_mul_log_le`: for `0 ≤ t` and `t ≤ x / 2`,
  `(x - t) * log (x - t) - x * log x ≤ -t * (log x - log 2 + 1)`.
* `TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub`: for `0 < a` and `0 ≤ u`, the gap
  between the graph and the supporting line at `a` is at least `(√u - √a) ^ 2`.
* `TauCeti.mul_log_sub_mul_log_sub_le_sq_div`: for `0 < a` and `0 ≤ u`, that gap is at most
  `(u - a) ^ 2 / a`.
* `Real.sq_sub_le_mul_sub_mul_log_sub_log`: for `0 < p, q ≤ M`,
  `(p - q) ^ 2 ≤ M * ((p - q) * (log p - log q))`, the strong monotonicity of the logarithm on
  `(0, M]`.
* `Real.mul_sq_log_sub_log_le_sub_mul_log_sub_log`: for `m ≤ p, q` with `0 < p, q`,
  `m * (log p - log q) ^ 2 ≤ (p - q) * (log p - log q)`, the strong monotonicity of the
  exponential on `[log m, ∞)`.
* `Real.abs_mul_log_le_one_add_sq`: `|x * log x| ≤ 1 + x ^ 2` for every real `x`.
* `Real.abs_mul_log_max_le`: for `0 ≤ x` and `ε ≤ 1`, `|x * log (max x ε)| ≤ |x * log x|`.
* `Real.abs_add_mul_log_add_add_sub_mul_log_sub_sub_two_mul_mul_log_le`: Zygmund's condition
  `|(x + h) log (x + h) + (x - h) log (x - h) - 2 x log x| ≤ 30 |h|`.
* `Real.ofReal_negMulLog`: for `0 ≤ x`, `ofReal (negMulLog x) = ofReal x * ofReal (-log x)`, the
  form in which entropy sums over measures in `ℝ≥0∞` split off the mass of a set.
* `Real.negMulLog_add_le`: `negMulLog` is subadditive on `[0, ∞)`,
  `negMulLog (x + y) ≤ negMulLog x + negMulLog y`.
* `Real.le_sub_div_log_sub_log`: for `m ≤ a, b` with `0 < a, b` and `log a ≠ log b`,
  `m ≤ (a - b) / (log a - log b)`, the difference quotient form of the preceding estimate.
* `Real.mul_abs_log_sub_log_le`, `Real.abs_log_sub_log_le`: Lipschitz bounds
  `m * |log a - log b| ≤ |a - b|` for `m ≤ a, b` and `|log a - log b| ≤ |a - b|` on `[1, ∞)`.
* `Real.monotoneOn_mul_one_sub_log`: `r ↦ r * (1 - log r)` is nondecreasing on `[0, 1]`.
* `Real.tendsto_negMulLog_div_atTop_atBot`: `negMulLog x / x` tends to `-∞` as `x → ∞`.

`Real.mul_log_sub_mul_log_ge` is the tangent line at `a`, whose slope `log a + 1` is the
derivative `Real.deriv_mul_log` of the function. It is stated for `u = 0` as well, where the
convention `0 * log 0 = 0` of Mathlib makes its left side `-a * log a`, so that it applies at the
boundary of the domain without a case split.

`Real.sub_mul_log_le` is the loss of the function at a value `x` that gives up an amount `t`: the
tangent line at `x - t` bounds the loss by `-t * (log (x - t) + 1)`, and the hypothesis
`t ≤ x / 2`, which bounds `log (x - t)` from below by `log x - log 2`, is where the constant
`log 2` of the statement comes from. It is stated for `t = 0`, and for the `x = 0` that the
hypotheses then force, so that a caller whose amount `t` may vanish needs no separate case.

`TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub` quantifies the tangent line estimate. The
gap `u * log u - a * log a - (u - a) * (log a + 1)` equals `u * log (u / a) - u + a`, the
integrand of a relative entropy, and `(√u - √a) ^ 2` is the integrand of a squared Hellinger
distance, so it is the pointwise comparison of these two divergences. It is what makes relative
entropy quantitatively strictly convex. `TauCeti.mul_log_sub_mul_log_sub_le_sq_div` is the
matching upper bound by the `χ²` integrand `(u - a) ^ 2 / a`.
-/
public section

namespace Real

/-- The `x log x` transform of a product, including zero and signed inputs. -/
theorem mul_log_mul (c t : ℝ) :
    (c * t) * log (c * t) = c * (t * log t) + (c * log c) * t := by
  have h := negMulLog_mul c t
  simp only [negMulLog_eq_neg] at h
  linear_combination -h

/-- The `x log x` transform under normalization by a nonzero scalar. -/
theorem mul_normalized_mul_log (c a : ℝ) (hc : c ≠ 0) :
    c * ((c⁻¹ * a) * log (c⁻¹ * a)) = a * log a - a * log c := by
  have h := congrArg (fun t : ℝ ↦ c * t) (mul_log_mul c⁻¹ a)
  simp only [log_inv] at h
  field_simp [hc] at h ⊢
  linarith

/-- The weighted logarithm of a quotient splits when a zero denominator forces the numerator
to vanish, including at zero. -/
theorem mul_log_div_of_zero_imp (a b : ℝ) (h : b = 0 → a = 0) :
    a * log (a / b) = a * log a - a * log b := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := fun hb ↦ ha (h hb)
    exact mul_log_div _ hb

/-- If `|s| ≤ t`, then `‖s * log s‖ ≤ ‖t * log t‖ + 1`. The additive constant bounds
the negative part of `x * log x` on nonnegative inputs. -/
theorem norm_mul_log_le_of_abs_le {s t : ℝ} (hst : |s| ≤ t) :
    ‖s * log s‖ ≤ ‖t * log t‖ + 1 := by
  have ht : 0 ≤ t := (abs_nonneg s).trans hst
  have hnorm : ‖s * log s‖ = ‖|s| * log |s|‖ := by simp [log_abs]
  rw [hnorm, Real.norm_eq_abs]
  have hupper := convexOn_mul_log.le_max_of_mem_Icc
    (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht)
    (Set.mem_Icc.mpr ⟨abs_nonneg s, hst⟩)
  have hlower := self_sub_one_le_mul_log (abs_nonneg s)
  simp only [zero_mul, log_zero] at hupper
  apply abs_le.mpr
  constructor
  · linarith [norm_nonneg (t * log t), abs_nonneg s]
  · have hmax : max 0 (t * log t) ≤ ‖t * log t‖ := by
      rw [Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (le_abs_self _)
    linarith

/-- The supporting line of the convex function `u ↦ u * log u` at a positive point `a` lies below
the graph at every nonnegative `u`: with the slope `log a + 1` of `Real.deriv_mul_log`,
`u * log u - a * log a ≥ (u - a) * (log a + 1)`. -/
theorem mul_log_sub_mul_log_ge {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u * log u - a * log a ≥ (u - a) * (log a + 1) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp only [log_zero, mul_zero, zero_sub]
    linarith
  -- Scale `log a - log u ≤ a / u - 1` by `u`.
  have hlog : log a - log u ≤ a / u - 1 := by
    rw [← log_div ha.ne' hu.ne']
    exact log_le_sub_one_of_pos (div_pos ha hu)
  have hau : a / u * u = a := div_mul_cancel₀ a hu.ne'
  linarith [mul_le_mul_of_nonneg_left hlog hu.le]

/-- The scalar form of Klein's inequality: `a - b ≤ a * log a - a * log b` for `0 ≤ a, b`,
provided `a = 0` whenever `b = 0`. For `0 < b` it is the supporting line
`Real.mul_log_sub_mul_log_ge` at `b`; the proviso excludes `b = 0 < a`, where it fails. -/
theorem sub_le_mul_log_sub_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * log a - a * log b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [hab rfl]
  nlinarith [mul_log_sub_mul_log_ge hb ha]

/-- The equality case of the scalar Klein inequality `Real.sub_le_mul_log_sub_mul_log`: for
`0 ≤ a, b` with `a = 0` whenever `b = 0`, `a * log a - a * log b = a - b` only for `a = b`. -/
theorem eq_of_mul_log_sub_mul_log_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b = 0 → a = 0) (h : a * log a - a * log b = a - b) : a = b := by
  rcases hb.eq_or_lt with rfl | hb
  · exact hab rfl
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_mul, zero_mul, sub_self, zero_sub] at h
    linarith
  by_contra hne
  -- For `b / a ≠ 1`, the strict inequality `log (b / a) < b / a - 1` makes the gap positive.
  have hlt := log_lt_sub_one_of_pos (div_pos hb ha) (by
    rwa [ne_eq, div_eq_one_iff_eq ha.ne', eq_comm])
  rw [log_div hb.ne' ha.ne'] at hlt
  have hba : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  nlinarith [mul_lt_mul_of_pos_left hlt ha]

/-- Adding a nonnegative amount to the argument of the logarithm increases `x * log x`
when `x` is nonnegative. -/
theorem mul_log_le_mul_log_add {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    x * log x ≤ x * log (x + s) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact mul_le_mul_of_nonneg_left (log_le_log hx (le_add_of_nonneg_right hs)) hx.le

/-- Adding `s ≥ 0` inside the logarithm increases `x * log x` by at most `s` for `x ≥ 0`. -/
theorem mul_log_add_le_mul_log_add {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    x * log (x + s) ≤ x * log x + s := by
  linarith [sub_le_mul_log_sub_mul_log hx (add_nonneg hx hs) (fun h ↦ by linarith)]

/-- `q * negMulLog (p / q) = p * log (q / p)`: the `negMulLog` of a ratio, rescaled, as a term of
the conditional entropy. Both sides vanish when `q = 0`. -/
theorem mul_negMulLog_div (p q : ℝ) : q * negMulLog (p / q) = p * log (q / p) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [negMulLog, show q / p = (p / q)⁻¹ from (inv_div p q).symm, log_inv]
    field_simp

/-- For `rⱼ ≥ 0` summing to `p`, `p * ∑ⱼ negMulLog (rⱼ / p) = ∑ⱼ negMulLog rⱼ - negMulLog p`:
rescaled entropy of the normalised weights `rⱼ / p`, as in the chain rule for entropy. -/
theorem mul_sum_negMulLog_div {κ : Type*} [Fintype κ] {p : ℝ} {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hsum : ∑ j, r j = p) :
    p * ∑ j, negMulLog (r j / p) = ∑ j, negMulLog (r j) - negMulLog p := by
  by_cases hp : p = 0
  · have : ∀ j, r j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hr k).1 (hsum.trans hp) j (Finset.mem_univ j)
    simp [hp, this]
  have key : ∀ j, p * negMulLog (r j / p) = negMulLog (r j) + r j * log p := fun j ↦ by
    by_cases hrj : r j = 0
    · simp [hrj]
    rw [negMulLog, negMulLog, log_div hrj hp]
    field_simp
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, negMulLog]
  ring

/-- The term `p * log (q / p)` of the conditional entropy is nonnegative for `0 ≤ p ≤ q`. -/
theorem mul_log_div_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) : 0 ≤ p * log (q / p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  · exact mul_nonneg hp.le (log_nonneg ((one_le_div hp).mpr hpq))

/-- The loss of the function `u ↦ u * log u` at a value `x` that gives up an amount `t`, where
`0 ≤ t` and `t ≤ x / 2`, is at most `-t * (log x - log 2 + 1)`: the supporting line
`Real.mul_log_sub_mul_log_ge` at `x - t` bounds the loss by `-t * (log (x - t) + 1)`, and
`x - t ≥ x / 2` bounds `log (x - t)` from below by `log x - log 2`.

The case `x = 0`, which the hypotheses force together with `t = 0` and which makes both sides
zero, is included. -/
theorem sub_mul_log_le {x t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x / 2) :
    (x - t) * log (x - t) - x * log x ≤ -t * (log x - log 2 + 1) := by
  rcases (show 0 ≤ x by linarith).eq_or_lt with rfl | hx0
  · obtain rfl : t = 0 := by linarith
    simp
  have hxt0 : 0 < x - t := by linarith
  have h1 := mul_log_sub_mul_log_ge hxt0 hx0.le
  have h2 : log x - log 2 ≤ log (x - t) := by
    rw [← log_div hx0.ne' two_ne_zero]
    exact log_le_log (by positivity) (by linarith)
  linarith [mul_le_mul_of_nonneg_left h2 ht0]

/-- The logarithm is strongly monotone on `(0, M]`: for `0 < p, q ≤ M`,
`(p - q) ^ 2 ≤ M * ((p - q) * (log p - log q))`. The product `(p - q) * (log p - log q)` is the
sum of the gaps of the supporting lines `Real.mul_log_sub_mul_log_ge` of `u ↦ u * log u` at `p`
and at `q`, so this bounds that symmetrised gap below by `(p - q) ^ 2 / M`. -/
theorem sq_sub_le_mul_sub_mul_log_sub_log {p q M : ℝ} (hp : 0 < p) (hq : 0 < q) (hpM : p ≤ M)
    (hqM : q ≤ M) : (p - q) ^ 2 ≤ M * ((p - q) * (log p - log q)) := by
  wlog hqp : q ≤ p generalizing p q
  · have h := this hq hp hqM hpM (le_of_not_ge hqp)
    linarith
  -- Scale `log p - log q ≥ 1 - q / p` by `p * (p - q) ≥ 0`, then enlarge `p` to `M`.
  have hlog : 1 - q / p ≤ log p - log q := by
    rw [← log_div hp.ne' hq.ne']
    simpa [inv_div] using one_sub_inv_le_log_of_pos (div_pos hp hq)
  have hpq : 0 ≤ p - q := sub_nonneg.2 hqp
  have hsq : (p - q) ^ 2 = p * ((p - q) * (1 - q / p)) := by field_simp
  have hgap : 0 ≤ (p - q) * (log p - log q) :=
    mul_nonneg hpq (sub_nonneg.2 (log_le_log hq hqp))
  rw [hsq]
  calc p * ((p - q) * (1 - q / p)) ≤ p * ((p - q) * (log p - log q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hpq) hp.le
    _ ≤ M * ((p - q) * (log p - log q)) := mul_le_mul_of_nonneg_right hpM hgap

/-- The exponential is strongly monotone on `[log m, ∞)`: for `0 < p, q` with `m ≤ p, q`,
`m * (log p - log q) ^ 2 ≤ (p - q) * (log p - log q)`. Equivalently, for `log p ≠ log q` the
difference quotient `(p - q) / (log p - log q)` of `exp` between `log q` and `log p` is at least
`m`. This is the counterpart of `Real.sq_sub_le_mul_sub_mul_log_sub_log`, with the roles of a
point and its logarithm exchanged. -/
theorem mul_sq_log_sub_log_le_sub_mul_log_sub_log {p q m : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hmp : m ≤ p) (hmq : m ≤ q) :
    m * (log p - log q) ^ 2 ≤ (p - q) * (log p - log q) := by
  wlog hqp : q ≤ p generalizing p q
  · have h := this hq hp hmq hmp (le_of_not_ge hqp)
    linarith
  -- Scale `q (log p - log q) ≤ p - q`, from `log y ≤ y - 1`, by `log p - log q ≥ 0`.
  have hlog : q * (log p - log q) ≤ p - q := by
    have h := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at h
    calc q * (log p - log q) ≤ q * (p / q - 1) := mul_le_mul_of_nonneg_left h hq.le
      _ = p - q := by field_simp
  have hgap : 0 ≤ log p - log q := sub_nonneg.2 (log_le_log hq hqp)
  calc m * (log p - log q) ^ 2 ≤ q * (log p - log q) ^ 2 :=
        mul_le_mul_of_nonneg_right hmq (sq_nonneg _)
    _ = (q * (log p - log q)) * (log p - log q) := by ring
    _ ≤ (p - q) * (log p - log q) := mul_le_mul_of_nonneg_right hlog hgap

/-- The difference quotient of `exp` between `log b` and `log a` is at least `m` when `m ≤ a, b`:
for `log a ≠ log b`, `m ≤ (a - b) / (log a - log b)`. -/
theorem le_sub_div_log_sub_log {a b m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hma : m ≤ a) (hmb : m ≤ b) (h₀ : log a - log b ≠ 0) :
    m ≤ (a - b) / (log a - log b) := by
  have hmono := mul_sq_log_sub_log_le_sub_mul_log_sub_log ha hb hma hmb
  have hD2 : 0 < (log a - log b) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h₀).symm
  have hquot : (a - b) / (log a - log b) =
      (a - b) * (log a - log b) / (log a - log b) ^ 2 := by
    field_simp
  rw [hquot, le_div_iff₀ hD2]
  exact hmono

/-- For `m ≤ a` and `m ≤ b`, `m * |log a - log b| ≤ |a - b|`. -/
theorem mul_abs_log_sub_log_le {a b m : ℝ} (hma : m ≤ a) (hmb : m ≤ b) :
    m * |log a - log b| ≤ |a - b| := by
  rcases le_or_gt m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (abs_nonneg _)).trans (abs_nonneg _)
  · rcases eq_or_ne (log a - log b) 0 with h₀ | h₀
    · simp [h₀]
    · have hpos : 0 < |log a - log b| := abs_pos.2 h₀
      have hsq : m * |log a - log b| ^ 2 ≤ |a - b| * |log a - log b| := by
        rw [sq_abs, ← abs_mul]
        exact (mul_sq_log_sub_log_le_sub_mul_log_sub_log (hm.trans_le hma) (hm.trans_le hmb)
          hma hmb).trans (le_abs_self _)
      rw [sq, ← mul_assoc] at hsq
      exact le_of_mul_le_mul_right hsq hpos

/-- `Real.log` is `1`-Lipschitz on `[1, ∞)`: for `1 ≤ a` and `1 ≤ b`,
`|log a - log b| ≤ |a - b|`. -/
theorem abs_log_sub_log_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |log a - log b| ≤ |a - b| := by
  simpa using mul_abs_log_sub_log_le ha hb

/-- The function `x ↦ x * log x` is at most quadratic in size: `|x * log x| ≤ 1 + x ^ 2` for every
real `x`. -/
theorem abs_mul_log_le_one_add_sq (x : ℝ) : |x * log x| ≤ 1 + x ^ 2 := by
  -- Below `1` in absolute value the function is bounded by `1`; above, `0 ≤ log |x| ≤ |x|`.
  rw [abs_mul, ← log_abs]
  rcases le_or_gt |x| 1 with hx | hx
  · rcases (abs_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [zero_mul]
      positivity
    · have := abs_log_mul_self_lt |x| h0 hx
      rw [mul_comm, abs_mul, abs_abs] at this
      nlinarith [sq_nonneg x]
  · have hlog : 0 ≤ log |x| := log_nonneg hx.le
    have hle : log |x| ≤ |x| := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [abs_of_nonneg hlog, ← sq_abs x, sq]
    nlinarith [abs_nonneg x]

/-- For `0 ≤ x` and `ε ≤ 1`, raising `x` to at least `ε` inside the logarithm does not increase
`|x log x|`: below `ε`, `|log ε| ≤ |log x|`. -/
theorem abs_mul_log_max_le {x ε : ℝ} (hx : 0 ≤ x) (hε : ε ≤ 1) :
    |x * log (max x ε)| ≤ |x * log x| := by
  rcases le_total ε x with hεx | hxε
  · rw [max_eq_left hεx]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [max_eq_right hxε, abs_mul, abs_mul, abs_of_nonpos (log_nonpos (hx.le.trans hxε) hε),
    abs_of_nonpos (log_nonpos hx.le (hxε.trans hε))]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hx hxε)) (abs_nonneg x)

/-- For `t ≥ 2` the second difference of `x ↦ x * log x` with step `1` is at most `2` in absolute
value. -/
private theorem abs_add_one_mul_log_add_add_sub_one_mul_log_sub_sub_two_mul_mul_log_le_two
    {t : ℝ} (ht : 2 ≤ t) :
    |(t + 1) * log (t + 1) + (t - 1) * log (t - 1) - 2 * (t * log t)| ≤ 2 := by
  -- The second difference is `t log (1 - 1 / t²) + log ((t + 1) / (t - 1))`, and the two terms
  -- lie in `[-1, 0]` and `[0, 2]`.
  have ha : 0 < t + 1 := by linarith
  have hb : 0 < t - 1 := by linarith
  have ht0 : 0 < t := by linarith
  -- `log ((t + 1) (t - 1) / t²)` lies in `[-1 / (t² - 1), 0]`.
  have hy : 0 < (t + 1) * (t - 1) / t ^ 2 := by positivity
  have hlogy : log ((t + 1) * (t - 1) / t ^ 2) = log (t + 1) + log (t - 1) - 2 * log t := by
    rw [log_div (by positivity) (by positivity), log_mul ha.ne' hb.ne', log_pow]
    push_cast
    ring
  have hy1 : log ((t + 1) * (t - 1) / t ^ 2) ≤ 0 :=
    (log_le_sub_one_of_pos hy).trans (by rw [sub_nonpos, div_le_one (by positivity)]; nlinarith)
  have hy2 : -1 / (t ^ 2 - 1) ≤ log ((t + 1) * (t - 1) / t ^ 2) := by
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos hy)
    have : t ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  -- `log ((t + 1) / (t - 1))` lies in `[0, 2 / (t - 1)]`.
  have hz : log (t + 1) - log (t - 1) = log ((t + 1) / (t - 1)) := (log_div ha.ne' hb.ne').symm
  have hz1 : 0 ≤ log ((t + 1) / (t - 1)) :=
    log_nonneg ((one_le_div hb).2 (by linarith))
  have hz2 : log ((t + 1) / (t - 1)) ≤ 2 :=
    (log_le_sub_one_of_pos (div_pos ha hb)).trans (by
      rw [sub_le_iff_le_add, div_le_iff₀ hb]
      linarith)
  have hsplit : (t + 1) * log (t + 1) + (t - 1) * log (t - 1) - 2 * (t * log t) =
      t * log ((t + 1) * (t - 1) / t ^ 2) + log ((t + 1) / (t - 1)) := by
    rw [hlogy, ← hz]
    ring
  have hty : -1 ≤ t * log ((t + 1) * (t - 1) / t ^ 2) := by
    have h1 : -1 ≤ t * (-1 / (t ^ 2 - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by nlinarith)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hy2 ht0.le)
  rw [hsplit, abs_le]
  constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0.le hy1]

/-- The second difference of `x ↦ x * log x` with step `1` is bounded: for every real `t`,
`|(t + 1) log (t + 1) + (t - 1) log (t - 1) - 2 t log t| ≤ 30`. -/
private theorem abs_add_one_mul_log_add_add_sub_one_mul_log_sub_sub_two_mul_mul_log_le
    (t : ℝ) :
    |(t + 1) * log (t + 1) + (t - 1) * log (t - 1) - 2 * (t * log t)| ≤ 30 := by
  -- The case `t ≤ -2` follows from the case `t ≥ 2` by oddness.
  rcases le_or_gt 2 t with ht | ht
  · exact (abs_add_one_mul_log_add_add_sub_one_mul_log_sub_sub_two_mul_mul_log_le_two ht).trans
      (by norm_num)
  rcases le_or_gt t (-2) with ht' | ht'
  · have := abs_add_one_mul_log_add_add_sub_one_mul_log_sub_sub_two_mul_mul_log_le_two
      (t := -t) (by linarith)
    have hodd : (-t + 1) * log (-t + 1) + (-t - 1) * log (-t - 1) - 2 * (-t * log (-t)) =
        -((t + 1) * log (t + 1) + (t - 1) * log (t - 1) - 2 * (t * log t)) := by
      rw [show -t + 1 = -(t - 1) by ring, show -t - 1 = -(t + 1) by ring, log_neg_eq_log,
        log_neg_eq_log, log_neg_eq_log]
      ring
    rw [hodd, abs_neg] at this
    exact this.trans (by norm_num)
  · -- For `|t| < 2` each of the three terms is bounded.
    have h₁ := abs_mul_log_le_one_add_sq (t + 1)
    have h₂ := abs_mul_log_le_one_add_sq (t - 1)
    have h₃ := abs_mul_log_le_one_add_sq t
    have hsq : t ^ 2 ≤ 4 := by nlinarith
    calc |(t + 1) * log (t + 1) + (t - 1) * log (t - 1) - 2 * (t * log t)|
        ≤ |(t + 1) * log (t + 1)| + |(t - 1) * log (t - 1)| + 2 * |t * log t| := by
          simpa [sub_eq_add_neg, abs_mul] using
            abs_add_three ((t + 1) * log (t + 1)) ((t - 1) * log (t - 1)) (-(2 * (t * log t)))
      _ ≤ 30 := by nlinarith

/-- **`x ↦ x * log x` satisfies Zygmund's condition.** Its second differences are at most a
multiple of the step: `|(x + h) log (x + h) + (x - h) log (x - h) - 2 x log x| ≤ 30 |h|`. The
function is not Lipschitz near `0`, where its derivative `log |x| + 1` is unbounded. -/
theorem abs_add_mul_log_add_add_sub_mul_log_sub_sub_two_mul_mul_log_le (x h : ℝ) :
    |(x + h) * log (x + h) + (x - h) * log (x - h) - 2 * (x * log x)| ≤ 30 * |h| := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [add_zero, sub_zero, abs_zero, mul_zero]
    rw [abs_nonpos_iff]
    ring
  -- Reduce to `h = 1` by the scaling `(h u) log (h u) = h u log h + h (u log u)`, whose first term
  -- is linear in `u` and so has vanishing second differences.
  have hscale (u : ℝ) : h * u * log (h * u) = h * u * log h + h * (u * log u) := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [log_mul hh hu]
      ring
  set t := x / h with ht
  have hx : x = h * t := by
    rw [ht]
    field_simp
  have heq : (x + h) * log (x + h) + (x - h) * log (x - h) - 2 * (x * log x) =
      h * ((t + 1) * log (t + 1) + (t - 1) * log (t - 1) - 2 * (t * log t)) := by
    rw [hx, show h * t + h = h * (t + 1) by ring, show h * t - h = h * (t - 1) by ring,
      hscale, hscale, ← mul_assoc, hscale]
    ring
  rw [heq, abs_mul, mul_comm 30]
  exact mul_le_mul_of_nonneg_left
    (abs_add_one_mul_log_add_add_sub_one_mul_log_sub_sub_two_mul_mul_log_le t) (abs_nonneg h)

/-- `negMulLog x = x * (-log x)`, read in `ℝ≥0∞` for `0 ≤ x`. -/
theorem ofReal_negMulLog {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (negMulLog x) = ENNReal.ofReal x * ENNReal.ofReal (-log x) := by
  rw [← ENNReal.ofReal_mul hx, negMulLog, neg_mul, mul_neg]

/-- `negMulLog` is subadditive on `[0, ∞)`: `negMulLog (x + y) ≤ negMulLog x + negMulLog y`. -/
theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) ≤ negMulLog x + negMulLog y := by
  have h1 := mul_log_le_mul_log_add hx hy
  have h2 := mul_log_le_mul_log_add hy hx
  rw [add_comm y x] at h2
  have e : negMulLog (x + y) = -(x * log (x + y)) + -(y * log (x + y)) := by
    rw [negMulLog]
    ring
  rw [e, negMulLog, negMulLog]
  linarith

/-- The log-Lipschitz modulus `r ↦ r * (1 - log r)` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_mul_one_sub_log :
    MonotoneOn (fun r : ℝ ↦ r * (1 - log r)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases hy.1.eq_or_lt with rfl | hy0
  · rw [le_antisymm hxy hx.1]
  -- The supporting line of `u ↦ u * log u` at `y` has slope `log y + 1 ≤ 1`.
  have h := mul_log_sub_mul_log_ge hy0 hx.1
  have hlog := mul_nonneg (sub_nonneg.2 hxy) (neg_nonneg.2 (log_nonpos hy.1 hy.2))
  linarith

/-- `negMulLog x / x` tends to `-∞` as `x → ∞`. -/
theorem tendsto_negMulLog_div_atTop_atBot :
    Filter.Tendsto (fun x ↦ negMulLog x / x) Filter.atTop Filter.atBot := by
  refine (Filter.tendsto_neg_atTop_atBot.comp tendsto_log_atTop).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with x hx
  rw [Function.comp_apply, negMulLog]
  field_simp

end Real

namespace TauCeti

open Real

/-- The gap between the convex function `u ↦ u * log u` and its supporting line at a positive
point `a` dominates the squared difference of square roots: for every nonnegative `u`,
`(√u - √a) ^ 2 ≤ u * log u - a * log a - (u - a) * (log a + 1)`. This strengthens
`Real.mul_log_sub_mul_log_ge`; the right side is `u * log (u / a) - u + a`. -/
theorem sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    (√u - √a) ^ 2 ≤ u * log u - a * log a - (u - a) * (log a + 1) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [sq_sqrt ha.le, mul_add]
  -- Write `u = s ^ 2` and `a = c ^ 2`, and scale `log s - log c ≥ 1 - c / s` by `s ^ 2`.
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ u = s ^ 2 := ⟨√u, sqrt_pos.2 hu, (sq_sqrt hu.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 0 < c ∧ a = c ^ 2 := ⟨√a, sqrt_pos.2 ha, (sq_sqrt ha.le).symm⟩
  have hlog : 1 - c / s ≤ log s - log c := by
    rw [← log_div hs.ne' hc.ne']
    simpa [inv_div] using one_sub_inv_le_log_of_pos (div_pos hs hc)
  have hcs : s ^ 2 * (1 - c / s) = s ^ 2 - s * c := by field_simp
  rw [sqrt_sq hs.le, sqrt_sq hc.le, log_pow, log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg s)]

/-- The gap between the convex function `u ↦ u * log u` and its supporting line at a positive
point `a` is at most quadratic in `u - a`: for every nonnegative `u`,
`u * log u - a * log a - (u - a) * (log a + 1) ≤ (u - a) ^ 2 / a`. The left side is
`u * log (u / a) - u + a`, a relative-entropy integrand, and the right side the corresponding
`χ²` integrand. Together with `Real.mul_log_sub_mul_log_ge`, the gap lies between `0` and
`(u - a) ^ 2 / a`, so it is `O((u - a) ^ 2)`. -/
theorem mul_log_sub_mul_log_sub_le_sq_div {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u * log u - a * log a - (u - a) * (log a + 1) ≤ (u - a) ^ 2 / a := by
  rw [le_div_iff₀ ha]
  rcases hu.eq_or_lt with rfl | hu
  · simp only [log_zero, mul_zero, zero_sub]
    nlinarith
  have hlog : log u - log a ≤ u / a - 1 := by
    rw [← log_div hu.ne' ha.ne']
    exact log_le_sub_one_of_pos (div_pos hu ha)
  have hua : u / a * a = u := div_mul_cancel₀ u ha.ne'
  nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hu.le ha.le)]

end TauCeti
