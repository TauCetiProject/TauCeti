/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MeanInequalities.PowerMean
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds

/-!
# The logarithmic mean

The logarithmic mean of two positive reals is `L(a, b) = (a - b) / (log a - log b)` for `a ≠ b`
and `L(a, a) = a`. It lies strictly between the geometric mean and the power mean of exponent
`1 / 3` (Lin), and the exponent `1 / 3` cannot be lowered.

## Main definitions

* `TauCeti.logMean a b`: the logarithmic mean, with value `a` on the diagonal. It is meant for
  `a, b > 0`; elsewhere it is the same formula with Lean's `Real.log`.

## Main results

* `TauCeti.dslope_exp_eq_logMean` gives the divided difference of `exp` as a logarithmic mean.
* `TauCeti.logMean_eq_integral`: `L(a, b) = ∫₀¹ a ^ (1 - t) b ^ t dt` for `a, b > 0`;
* `TauCeti.logMean_mul_mul`: `L(k a, k b) = k L(a, b)` for nonzero `a`, `b`;
* `TauCeti.sqrt_mul_lt_logMean`: `√(a b) < L(a, b)` for distinct `a, b > 0`;
* `TauCeti.logMean_lt_powerMean`: `L(a, b) < M_(1/3)(a, b)` for distinct `a, b > 0`, where
  `M_(1/3)` is the power mean of exponent `1 / 3` with equal weights (Lin's inequality);
* `TauCeti.sqrt_mul_lt_logMean_and_logMean_lt_powerMean`: both bounds together;
* `TauCeti.exists_powerMean_lt_logMean`: for every `r < 1 / 3` some `a, b > 0` have
  `M_r(a, b) < L(a, b)`.

## Method

Both sides of each bound are homogeneous of degree one, so it suffices to compare at `(1, t ^ 2)`
and `(1, t ^ 3)`. The geometric bound is `log t < sinh (log t) = (t - t⁻¹) / 2` for `t > 1`
and its reverse for `t < 1`. Lin's bound is the sign of
`g (t) = log t - 8 (t ^ 3 - 1) / (3 (1 + t) ^ 3)`, which vanishes at `1` and has derivative
`(t - 1) ^ 4 / (t (1 + t) ^ 4)`. For the sharpness, at `(e ^ (-s), e ^ s)` the logarithmic mean
is `sinh s / s ≥ 1 + s ^ 2 / 6`, while `M_r = cosh (r s) ^ (1 / r) ≤ exp (r s ^ 2 / 2)`.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Kluwer, 2003, Chapter II,
  Theorem 15, p. 168; Chapter VI, Theorem 7 and Remark (xi), pp. 388–389.
* T. P. Lin, The power mean and the logarithmic mean, *Amer. Math. Monthly* 81 (1974), 879–883.
-/

public section

open Real Set

namespace TauCeti

/-- The logarithmic mean `(a - b) / (log a - log b)` of `a` and `b`, with value `a` when
`a = b`. It is meant for `a, b > 0`. -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- The defining formula of `TauCeti.logMean`. -/
theorem logMean_def (a b : ℝ) :
    logMean a b = if a = b then a else (a - b) / (Real.log a - Real.log b) := (rfl)

/-- The logarithmic mean of a number with itself is that number. -/
@[simp] theorem logMean_self (a : ℝ) : logMean a a = a := by
  simp [logMean_def]

/-- The logarithmic mean of distinct numbers is `(a - b) / (log a - log b)`. -/
theorem logMean_of_ne {a b : ℝ} (h : a ≠ b) :
    logMean a b = (a - b) / (Real.log a - Real.log b) := by
  simp [logMean_def, h]

/-- The logarithmic mean is symmetric. -/
theorem logMean_comm (a b : ℝ) : logMean a b = logMean b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  rw [logMean_of_ne h, logMean_of_ne h.symm, ← neg_sub b a, ← neg_sub (Real.log b),
    neg_div_neg_eq]

/-- The divided difference of the exponential is the logarithmic mean of its endpoint
values, including when the endpoints coincide. -/
theorem dslope_exp_eq_logMean (x y : ℝ) :
    dslope exp x y = logMean (exp x) (exp y) := by
  rcases eq_or_ne x y with rfl | h
  · rw [dslope_same, Real.deriv_exp, logMean_self]
  rw [dslope_of_ne _ h.symm, slope_def_field, logMean_comm,
    logMean_of_ne (exp_injective.ne h.symm), log_exp, log_exp]

/-- The logarithmic mean is homogeneous of degree one: `L(k a, k b) = k L(a, b)` for every `k`
and nonzero `a` and `b`. -/
theorem logMean_mul_mul (k : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logMean (k * a) (k * b) = k * logMean a b := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rcases eq_or_ne a b with rfl | h
  · simp
  rw [logMean_of_ne h, logMean_of_ne (mul_right_injective₀ hk |>.ne h), Real.log_mul hk ha,
    Real.log_mul hk hb, add_sub_add_left_eq_sub, ← mul_sub, mul_div_assoc]

/-- The logarithmic mean of positive numbers is positive. -/
theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [logMean_of_ne h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (Real.log_lt_log ha h))
  · simpa using ha
  · rw [logMean_of_ne h.ne']
    exact div_pos (sub_pos.2 h) (sub_pos.2 (Real.log_lt_log hb h))

/-- For nonzero `a`, `b` the logarithmic mean is `a` times that of `1` and `b / a`. -/
theorem logMean_eq_mul_logMean_one_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logMean a b = a * logMean 1 (b / a) := by
  rw [← logMean_mul_mul a one_ne_zero (div_ne_zero hb ha), mul_one, mul_div_cancel₀ b ha]

/-- **The integral representation of the logarithmic mean**: for `a, b > 0`,
`L(a, b) = ∫₀¹ a ^ (1 - t) b ^ t dt`. -/
theorem logMean_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = ∫ t in (0 : ℝ)..1, a ^ (1 - t) * b ^ t := by
  have hfun (t : ℝ) : a ^ (1 - t) * b ^ t =
      a * Real.exp ((Real.log b - Real.log a) * t) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
    have h : a * Real.exp ((Real.log b - Real.log a) * t) =
        Real.exp (Real.log a + (Real.log b - Real.log a) * t) := by
      rw [Real.exp_add, Real.exp_log ha]
    rw [h]
    congr 1
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul]
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hc : Real.log b - Real.log a ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hab (Real.log_injOn_pos hb ha h).symm
  have hc' : Real.log a - Real.log b ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hab (Real.log_injOn_pos ha hb h)
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.exp t) hc, integral_exp, mul_one,
    mul_zero, Real.exp_zero, Real.exp_sub, Real.exp_log ha, Real.exp_log hb, logMean_of_ne hab,
    smul_eq_mul]
  rw [div_sub_one ha.ne', ← neg_sub (Real.log a), inv_neg]
  field_simp
  ring

/-- The normalized geometric bound: `t < L(1, t ^ 2)` for `t > 0`, `t ≠ 1`. -/
private theorem lt_logMean_one_sq {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    t < logMean 1 (t ^ 2) := by
  have hne : (1 : ℝ) ≠ t ^ 2 := fun h ↦
    ht1 ((pow_eq_one_iff_of_nonneg ht.le two_ne_zero).1 h.symm)
  have h' : t * ((t - t⁻¹) / 2) = (t ^ 2 - 1) / 2 := by field_simp
  rw [logMean_of_ne hne, Real.log_one, Real.log_pow, zero_sub, Nat.cast_ofNat]
  rcases ht1.lt_or_gt with h | h
  · have hlog := Real.log_neg ht h
    have hs := mul_lt_mul_of_pos_left (Real.sinh_lt_self_iff.2 hlog) ht
    rw [Real.sinh_log ht, h'] at hs
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · have hlog := Real.log_pos h
    have hs := mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.2 hlog) ht
    rw [Real.sinh_log ht, h'] at hs
    rw [lt_div_iff_of_neg (by linarith)]
    linarith

/-- **The logarithmic mean exceeds the geometric mean**: `√(a b) < L(a, b)` for distinct
`a, b > 0` (Bullen, Chapter II, Theorem 15). -/
theorem sqrt_mul_lt_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.sqrt (a * b) < logMean a b := by
  set t := Real.sqrt (b / a) with ht_def
  have hba : 0 < b / a := div_pos hb ha
  have ht : 0 < t := Real.sqrt_pos.2 hba
  have ht2 : t ^ 2 = b / a := Real.sq_sqrt hba.le
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, one_pow, eq_comm, div_eq_one_iff_eq ha.ne'] at ht2
    exact hab ht2.symm
  have hsqrt : Real.sqrt (a * b) = a * t := by
    rw [ht_def, ← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    congr 1
    field_simp
  rw [hsqrt, logMean_eq_mul_logMean_one_div ha.ne' hb.ne', ← ht2]
  exact mul_lt_mul_of_pos_left (lt_logMean_one_sq ht ht1) ha

/-- The function `g (t) = log t - 8 (t ^ 3 - 1) / (3 (1 + t) ^ 3)` of Lin's bound. -/
private noncomputable def linAux (t : ℝ) : ℝ :=
  Real.log t - 8 * (t ^ 3 - 1) / (3 * (1 + t) ^ 3)

/-- The derivative of Lin's auxiliary function is `(t - 1) ^ 4 / (t (1 + t) ^ 4)`. -/
private theorem hasDerivAt_linAux {t : ℝ} (ht : 0 < t) :
    HasDerivAt linAux ((t - 1) ^ 4 / (t * (1 + t) ^ 4)) t := by
  have hn : HasDerivAt (fun t : ℝ ↦ 8 * (t ^ 3 - 1)) (24 * t ^ 2) t := by
    convert ((hasDerivAt_pow 3 t).sub_const 1).const_mul 8 using 1
    norm_num
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ 3 * (1 + t) ^ 3) (9 * (1 + t) ^ 2) t := by
    convert (((hasDerivAt_id' t).const_add 1).fun_pow 3).const_mul 3 using 1
    norm_num
    ring
  have h1 : (3 : ℝ) * (1 + t) ^ 3 ≠ 0 := by positivity
  unfold linAux
  convert (Real.hasDerivAt_log ht.ne').fun_sub (hn.fun_div hd h1) using 1
  field_simp
  ring

/-- The derivative of Lin's auxiliary function is positive away from `1`. -/
private theorem linAux_deriv_pos {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    0 < (t - 1) ^ 4 / (t * (1 + t) ^ 4) :=
  div_pos ((even_two_mul 2).pow_pos (sub_ne_zero.2 ht1)) (by positivity)

/-- Lin's auxiliary function is strictly increasing on `(0, 1]`. -/
private theorem strictMonoOn_linAux_Ioc : StrictMonoOn linAux (Ioc 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1)
    (fun t ht ↦ (hasDerivAt_linAux ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_linAux (interior_subset ht).1).hasDerivWithinAt) fun t ht ↦ by
      rw [interior_Ioc] at ht
      exact linAux_deriv_pos ht.1 ht.2.ne

/-- Lin's auxiliary function is strictly increasing on `[1, ∞)`. -/
private theorem strictMonoOn_linAux_Ici : StrictMonoOn linAux (Ici 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun t ht ↦ (hasDerivAt_linAux (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_linAux (zero_lt_one.trans_le (interior_subset ht))).hasDerivWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht
      exact linAux_deriv_pos (zero_lt_one.trans ht) ht.ne'

/-- Lin's auxiliary function vanishes at `1`. -/
private theorem linAux_one : linAux 1 = 0 := by
  norm_num [linAux]

/-- **Lin's bound, normalized**: `L(1, t ^ 3) < ((1 + t) / 2) ^ 3` for `t > 0`, `t ≠ 1`. -/
theorem logMean_one_pow_three_lt {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    logMean 1 (t ^ 3) < ((1 + t) / 2) ^ 3 := by
  have hne : (1 : ℝ) ≠ t ^ 3 := fun h ↦
    ht1 ((pow_eq_one_iff_of_nonneg ht.le (by norm_num)).1 h.symm)
  have h8 : 0 < 3 * (1 + t) ^ 3 := by positivity
  rw [logMean_of_ne hne, Real.log_one, Real.log_pow, zero_sub, Nat.cast_ofNat]
  rcases ht1.lt_or_gt with h | h
  · have hg := strictMonoOn_linAux_Ioc ⟨ht, h.le⟩ ⟨zero_lt_one, le_rfl⟩ h
    rw [linAux_one, linAux, sub_neg, lt_div_iff₀ h8] at hg
    rw [div_lt_iff₀ (by linarith [Real.log_neg ht h])]
    nlinarith
  · have hg := strictMonoOn_linAux_Ici (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
    rw [linAux_one, linAux, sub_pos, div_lt_iff₀ h8] at hg
    rw [div_lt_iff_of_neg (by linarith [Real.log_pos h])]
    nlinarith

/-- The power mean of exponent `1 / 3` of `a` and `b` with equal weights is
`((a ^ (1/3) + b ^ (1/3)) / 2) ^ 3`, here at `b = a t ^ 3`. -/
private theorem powerMean_one_third_mul_pow_three {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    powerMean ![1 / 2, 1 / 2] ![a, a * t ^ 3] (1 / 3) = a * ((1 + t) / 2) ^ 3 := by
  have hx : ![a, a * t ^ 3] = a • ![1, t ^ 3] := by
    ext i
    fin_cases i <;> simp
  rw [hx, powerMean_smul (fun i ↦ by fin_cases i <;> norm_num) (by simp; norm_num)
    (fun i _ ↦ by fin_cases i <;> simp [ht]) ha, powerMean_of_ne_zero _ _
    (by norm_num)]
  congr 1
  -- the cube-root lemmas `Real.pow_rpow_inv_natCast` and `Real.rpow_natCast` take the exponent
  -- as a cast natural number
  have h13 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have h3 : (t ^ 3) ^ (1 / 3 : ℝ) = t := by
    rw [h13, Real.pow_rpow_inv_natCast ht (by norm_num)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, h3]
  rw [h13, inv_inv, Real.rpow_natCast]
  ring

/-- **Lin's inequality**: `L(a, b) < M_(1/3)(a, b)` for distinct `a, b > 0`, where `M_(1/3)` is
the power mean of exponent `1 / 3` with equal weights (Bullen, Chapter VI, Remark (xi)). -/
theorem logMean_lt_powerMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logMean a b < powerMean ![1 / 2, 1 / 2] ![a, b] (1 / 3) := by
  set t := (b / a) ^ (1 / 3 : ℝ) with ht_def
  have hba : 0 < b / a := div_pos hb ha
  have ht : 0 < t := Real.rpow_pos_of_pos hba _
  -- `Real.rpow_inv_natCast_pow` takes the exponent as the inverse of a cast natural number
  have h13 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have ht3 : t ^ 3 = b / a := by
    rw [ht_def, h13, Real.rpow_inv_natCast_pow hba.le (by norm_num)]
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, one_pow, eq_comm, div_eq_one_iff_eq ha.ne'] at ht3
    exact hab ht3.symm
  have hb' : b = a * t ^ 3 := by rw [ht3, mul_div_cancel₀ b ha.ne']
  rw [logMean_eq_mul_logMean_one_div ha.ne' hb.ne', ← ht3, hb',
    powerMean_one_third_mul_pow_three ha.le ht.le]
  exact mul_lt_mul_of_pos_left (logMean_one_pow_three_lt ht ht1) ha

/-- **Lin's bounds**: `√(a b) < L(a, b) < M_(1/3)(a, b)` for distinct `a, b > 0`. -/
theorem sqrt_mul_lt_logMean_and_logMean_lt_powerMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    Real.sqrt (a * b) < logMean a b ∧ logMean a b < powerMean ![1 / 2, 1 / 2] ![a, b] (1 / 3) :=
  ⟨sqrt_mul_lt_logMean ha hb hab, logMean_lt_powerMean ha hb hab⟩

/-- The logarithmic mean of `e ^ (-s)` and `e ^ s` is `sinh s / s`. -/
private theorem logMean_exp_neg_exp {s : ℝ} (hs : s ≠ 0) :
    logMean (Real.exp (-s)) (Real.exp s) = Real.sinh s / s := by
  have hne : Real.exp (-s) ≠ Real.exp s := fun h ↦ hs (by linarith [Real.exp_injective h])
  rw [logMean_of_ne hne, Real.log_exp, Real.log_exp, Real.sinh_eq]
  field_simp
  ring

/-- The power mean of `e ^ (-s)` and `e ^ s` with equal weights at the exponent `r` is
`cosh (r s) ^ (1 / r)`; both sides are `1` at `r = 0`. -/
private theorem powerMean_exp_neg_exp (r s : ℝ) :
    powerMean ![1 / 2, 1 / 2] ![Real.exp (-s), Real.exp s] r = Real.cosh (r * s) ^ r⁻¹ := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [powerMean_zero, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    norm_num
  rw [powerMean_of_ne_zero _ _ hr, Fin.sum_univ_two, Real.cosh_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Real.exp_mul, ← Real.exp_mul]
  ring_nf

/-- **Sharpness of Lin's bound**: for every `r < 1 / 3` there are `a, b > 0` with
`M_r(a, b) < L(a, b)`, so the exponent `1 / 3` in `TauCeti.logMean_lt_powerMean` is the least
possible (Bullen, Chapter VI, Theorem 7). -/
theorem exists_powerMean_lt_logMean {r : ℝ} (hr : r < 1 / 3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ powerMean ![1 / 2, 1 / 2] ![a, b] r < logMean a b := by
  rcases le_or_gt r 0 with hr0 | hr0
  · -- For `r ≤ 0`, `M_r ≤ M_0 = G < L` at any two distinct points.
    refine ⟨1, 4, one_pos, by norm_num, ?_⟩
    calc powerMean ![1 / 2, 1 / 2] ![1, 4] r ≤ powerMean ![1 / 2, 1 / 2] ![1, 4] 0 :=
          powerMean_le_powerMean (fun i ↦ by fin_cases i <;> norm_num)
            (by norm_num [Fin.sum_univ_two]) (fun i _ ↦ by fin_cases i <;> norm_num) hr0
      _ = Real.sqrt (1 * 4) := by simp [Fin.prod_univ_two, Real.sqrt_eq_rpow]
      _ < logMean 1 4 := sqrt_mul_lt_logMean one_pos (by norm_num) (by norm_num)
  -- For `0 < r < 1 / 3`, compare at `(e ^ (-s), e ^ s)` with `s ^ 2 = 6 y`,
  -- `y = (1 - c) / (2 c)` and `c = 3 r`.
  set c := 3 * r with hc_def
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by linarith
  set y := (1 - c) / (2 * c) with hy_def
  have hcy : c * y = (1 - c) / 2 := by
    rw [hy_def]
    field_simp
  have hy : (1 - c) / 2 < y := div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  set s := Real.sqrt (6 * y)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 6 * y := Real.sq_sqrt (by linarith)
  -- `exp (c y) < 1 / (1 - c y) < 1 + y`, since `c y = (1 - c) / 2` and `(1 - c) / 2 < y`.
  have hprod : 1 < (1 + y) * (1 - c * y) := by
    have h : (1 + y) * (1 - c * y) = 1 + y - c * y - y * (c * y) := by ring
    rw [h, hcy]
    nlinarith
  refine ⟨Real.exp (-s), Real.exp s, Real.exp_pos _, Real.exp_pos _, ?_⟩
  rw [powerMean_exp_neg_exp, logMean_exp_neg_exp hs.ne']
  calc Real.cosh (r * s) ^ r⁻¹ ≤ Real.exp ((r * s) ^ 2 / 2) ^ r⁻¹ :=
        Real.rpow_le_rpow (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _)
          (inv_nonneg.2 hr0.le)
    _ = Real.exp (c * y) := by
        rw [← Real.exp_mul, mul_pow, hs2, hc_def]
        congr 1
        field_simp
        ring
    _ < 1 / (1 - c * y) := Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
    _ < 1 + y := by rwa [div_lt_iff₀ (by linarith)]
    _ = (s + s ^ 3 / 6) / s := by
        rw [eq_div_iff hs.ne']
        linear_combination (-s / 6) * hs2
    _ ≤ Real.sinh s / s := div_le_div_of_nonneg_right (Real.add_pow_three_div_six_le_sinh hs.le)
        hs.le

end TauCeti
