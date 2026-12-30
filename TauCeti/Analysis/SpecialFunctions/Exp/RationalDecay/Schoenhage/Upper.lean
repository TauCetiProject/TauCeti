/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.RationalDecay.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.Analysis.SpecialFunctions.Laguerre.Bound
import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence
import TauCeti.RingTheory.Polynomial.Laguerre.Sign

/-!
# Schönhage's upper bound for reciprocals of polynomials

The error of best uniform approximation of `e^{-x}` on `[0, ∞)` by reciprocals of polynomials of
degree at most `n` is at most `√2 / 3 ^ n`, the upper half of a theorem of Schönhage. The same
bound holds for rational functions of type `(m, n)` for every `m`.

The proof gives explicit polynomials for `n ≥ 1`. In the variable `t = 4 x`, the Laguerre expansion
of `e^{t/4}` is `∑ₖ (4/3) (-1/3) ^ k Lₖ(t)`; let `Sₙ` be its section of degree `n`. Then
`1 / Sₙ(t)` approximates `e^{-t/4}` within `√2 / 3 ^ n` for all `t ≥ 0`:

* as `|Lₖ(t)| ≤ e^{t/2}`, the remainder satisfies `|Sₙ(t) - e^{t/4}| ≤ (2/3) 3^{-n} e^{t/2}`, which
  is enough as long as `(2/3) 3^{-n} e^{t/4} ≤ 1 - √2 / 3`;
* for larger `t` the numbers `(-1) ^ k Lₖ(t)` with `k ≤ n` are positive, and
  `Sₙ(t) (e^{-t/4} + √2 / 3 ^ n)` increases with `t`.

This differs from the proof in Braess's book, which uses the best weighted polynomial approximation
of `e^{t/4}` on an interval.

## Main results

* `TauCeti.three_pow_mul_expDecayError_le`: `3 ^ n * E_{mn}(e^{-x}) ≤ √2` for all `m` and `n`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5, Theorem 5.3, (5.11), p. 140.
-/

public section

open Filter Finset Polynomial Real
open scoped Topology

namespace TauCeti

/-! ### Sections of the Laguerre expansion of `e^{t/4}` -/

/-- The section `Sₙ = ∑_{k ≤ n} (4/3) (-1/3) ^ k Lₖ` of the Laguerre expansion of `e^{t/4}`. -/
private noncomputable def expLaguerreSection (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (4 / 3 * (-1 / 3) ^ k) * laguerre 0 k

private theorem expLaguerreSection_zero : expLaguerreSection 0 = C (4 / 3) := by
  simp [expLaguerreSection]

private theorem expLaguerreSection_succ (n : ℕ) : expLaguerreSection (n + 1) =
    expLaguerreSection n + C (4 / 3 * (-1 / 3) ^ (n + 1)) * laguerre 0 (n + 1) :=
  sum_range_succ _ _

private theorem natDegree_expLaguerreSection_le (n : ℕ) :
    (expLaguerreSection n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
    ((natDegree_laguerre_le 0 k).trans (Nat.lt_succ_iff.1 (mem_range.1 hk)))

private theorem eval_zero_expLaguerreSection (n : ℕ) :
    (expLaguerreSection n).eval 0 = 1 - (-1 / 3) ^ (n + 1) := by
  induction n with
  | zero => norm_num [expLaguerreSection_zero]
  | succ n ih =>
    rw [expLaguerreSection_succ, eval_add, ih, eval_mul, eval_C, eval_zero_laguerre_zero_left]
    ring

/-- `Sₙ' = Sₙ / 4 - (1/3) (-1/3) ^ n Lₙ^{(1)}`. -/
private theorem derivative_expLaguerreSection (n : ℕ) :
    derivative (expLaguerreSection n) =
      C (1 / 4) * expLaguerreSection n - C (1 / 3 * (-1 / 3) ^ n) * laguerre 1 n := by
  induction n with
  | zero =>
    rw [expLaguerreSection_zero, derivative_C, laguerre_zero, mul_one, ← C_mul, ← C_sub]
    norm_num
  | succ n ih =>
    refine Polynomial.funext fun t ↦ ?_
    have h := congrArg (eval t) (laguerre_add_one_sub (0 : ℝ) n)
    have ih' := congrArg (eval t) ih
    simp only [zero_add, eval_sub, eval_mul, eval_C] at h ih'
    simp only [expLaguerreSection_succ, derivative_add, derivative_C_mul, derivative_laguerre,
      zero_add, eval_add, eval_sub, eval_mul, eval_neg, eval_C]
    linear_combination ih' + 1 / 9 * (-1 / 3) ^ n * h

/-! ### The remainder -/

/-- For `t ≥ 0`, `e^{-t/4} Sₙ(t)` is within `3^{-(n+1)} (n + 1) t e^{t/2}` of its value at `0`. -/
private theorem norm_exp_mul_eval_expLaguerreSection_sub_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (-(t / 4)) * (expLaguerreSection n).eval t - (1 - (-1 / 3) ^ (n + 1))‖ ≤
      (1 / 3) ^ (n + 1) * (n + 1) * exp (t / 2) * t := by
  -- `e^{-s/4} Sₙ(s)` has the derivative `-(1/3) (-1/3) ^ n Lₙ^{(1)}(s) e^{-s/4}`.
  have hderiv (s : ℝ) :
      HasDerivAt (fun s ↦ exp (-(s / 4)) * (expLaguerreSection n).eval s)
        (-(exp (-(s / 4)) * (1 / 3 * (-1 / 3) ^ n * (laguerre 1 n).eval s))) s := by
    have h := (((hasDerivAt_id' s).div_const 4).fun_neg.exp).fun_mul
      ((expLaguerreSection n).hasDerivAt s)
    rw [derivative_expLaguerreSection, eval_sub, eval_mul, eval_mul, eval_C, eval_C] at h
    exact h.congr_deriv (by ring)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 t)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) (C := (1 / 3) ^ (n + 1) * (n + 1) * exp (t / 2))
    (fun s hs ↦ ?_) (convex_Icc 0 t) (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
  · simpa [eval_zero_expLaguerreSection, abs_of_nonneg ht] using h
  · have hL := abs_eval_laguerre_natCast_le 1 n hs.1
    rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hL
    have h1 : exp (-(s / 4)) ≤ 1 := exp_le_one_iff.2 (by linarith [hs.1])
    have h2 : exp (s / 2) ≤ exp (t / 2) := exp_le_exp.2 (by linarith [hs.2])
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_of_nonneg (exp_pos _).le,
      norm_eq_abs ((laguerre 1 n).eval s)]
    calc exp (-(s / 4)) * (‖(1 / 3 : ℝ)‖ * ‖(-1 / 3 : ℝ)‖ ^ n * |(laguerre 1 n).eval s|)
        ≤ 1 * (‖(1 / 3 : ℝ)‖ * ‖(-1 / 3 : ℝ)‖ ^ n * ((n + 1) * exp (t / 2))) := by
          gcongr
          exact hL.trans (by gcongr)
      _ = (1 / 3) ^ (n + 1) * (n + 1) * exp (t / 2) := by norm_num; ring

/-- `|Sₙ(t) - e^{t/4}| ≤ (2/3) 3^{-n} e^{t/2}` for `t ≥ 0`. -/
private theorem abs_eval_expLaguerreSection_sub_exp_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(expLaguerreSection n).eval t - exp (t / 4)| ≤ 2 / 3 * (1 / 3) ^ n * exp (t / 2) := by
  -- The bound for `e^{-t/4} Sₙ(t)` shows that `Sₙ(t) → e^{t/4}`, so the remainder is at most the
  -- sum of the bounds for the omitted terms.
  have hpow : Tendsto (fun n : ℕ ↦ (-1 / 3 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hself : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1) * (n + 1) * exp (t / 2) * t) atTop
      (𝓝 0) := by
    have h := (((tendsto_self_mul_const_pow_of_abs_lt_one (r := (1 / 3 : ℝ))
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const (exp (t / 2))).mul_const t
    simpa [mul_comm] using h
  have h := (squeeze_zero_norm (norm_exp_mul_eval_expLaguerreSection_sub_le · ht) hself).add
    (hpow.const_sub 1)
  simp only [sub_add_cancel, sub_zero, zero_add] at h
  have hlim : Tendsto (fun n ↦ (expLaguerreSection n).eval t) atTop (𝓝 (exp (t / 4))) := by
    simpa [← mul_assoc, ← exp_add] using h.const_mul (exp (t / 4))
  refine (dist_le_of_le_geometric_of_tendsto (1 / 3) (4 / 9 * exp (t / 2)) (by norm_num)
    (fun k ↦ ?_) hlim n).trans_eq (by ring)
  have hL := abs_eval_laguerre_natCast_le 0 (k + 1) ht
  rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero] at hL
  rw [expLaguerreSection_succ, eval_add, dist_self_add_right, eval_mul, eval_C, norm_mul,
    norm_mul, norm_pow, norm_eq_abs ((laguerre 0 (k + 1)).eval t)]
  calc ‖(4 / 3 : ℝ)‖ * ‖(-1 / 3 : ℝ)‖ ^ (k + 1) * |(laguerre 0 (k + 1)).eval t|
      ≤ ‖(4 / 3 : ℝ)‖ * ‖(-1 / 3 : ℝ)‖ ^ (k + 1) * exp (t / 2) := by gcongr
    _ = 4 / 9 * exp (t / 2) * (1 / 3) ^ k := by norm_num; ring

/-- As long as `(2/3) 3^{-n} e^{t/4} ≤ 1 - √2 / 3`, the section `Sₙ(t)` is at least
`(√2 / 3) e^{t/4}`, and its reciprocal is within `√2 / 3 ^ n` of `e^{-t/4}`. -/
private theorem le_eval_expLaguerreSection_and_abs_sub_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : 2 / 3 * (1 / 3) ^ n * exp (t / 4) ≤ 1 - √2 / 3) :
    √2 / 3 * exp (t / 4) ≤ (expLaguerreSection n).eval t ∧
      |exp (-(t / 4)) - 1 / (expLaguerreSection n).eval t| ≤ √2 * (1 / 3) ^ n := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have hE := exp_pos (t / 4)
  have hEE : exp (t / 2) = exp (t / 4) * exp (t / 4) := by rw [← exp_add]; ring_nf
  have hR := abs_eval_expLaguerreSection_sub_exp_le n ht
  rw [hEE] at hR
  set S := (expLaguerreSection n).eval t
  set E := exp (t / 4)
  have hlow : √2 / 3 * E ≤ S := by
    nlinarith [(abs_le.1 hR).1, mul_le_mul_of_nonneg_right h hE.le]
  have hS : 0 < S := (mul_pos (div_pos h2 three_pos) hE).trans_le hlow
  refine ⟨hlow, ?_⟩
  rw [exp_neg, ← one_div, div_sub_div _ _ hE.ne' hS.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos hE hS), div_le_iff₀ (mul_pos hE hS)]
  calc |S - E| ≤ 2 / 3 * (1 / 3) ^ n * (E * E) := hR
    _ = √2 * (1 / 3) ^ n * (E * (√2 / 3 * E)) := by
        linear_combination (-(1 / 3 : ℝ) * (1 / 3) ^ n * E * E) * hsq
    _ ≤ √2 * (1 / 3) ^ n * (E * S) := by gcongr

/-! ### Large arguments -/

private theorem neg_one_div_three_pow (k : ℕ) : (-1 / 3 : ℝ) ^ k = (1 / 3) ^ k * (-1) ^ k := by
  rw [← mul_pow]
  norm_num

/-- If all terms of `Sₙ(t)` are nonnegative, the last one is at most `Sₙ(t)`. -/
private theorem last_le_eval_expLaguerreSection {n : ℕ} {t : ℝ}
    (hpos : ∀ k ≤ n, 0 ≤ (-1) ^ k * (laguerre 0 k).eval t) :
    4 / 3 * (1 / 3) ^ n * ((-1) ^ n * (laguerre 0 n).eval t) ≤ (expLaguerreSection n).eval t := by
  rw [expLaguerreSection, eval_finsetSum]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k ↦
    (C (4 / 3 * (-1 / 3) ^ k) * laguerre 0 k : ℝ[X]).eval t) (fun k hk ↦ ?_)
    (self_mem_range_succ n))
  · rw [eval_mul, eval_C, neg_one_div_three_pow]
    ring
  · have := hpos k (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [eval_mul, eval_C, neg_one_div_three_pow]
    calc (0 : ℝ) ≤ 4 / 3 * (1 / 3) ^ k * ((-1) ^ k * (laguerre 0 k).eval t) := by positivity
      _ = _ := by ring

/-- For `t ≥ 4 n + 2` the value `Sₙ(t)` is positive, `3 (n + 1) (Sₙ₊₁(t) - Sₙ(t))` is at most
`(t - 2 n - 1) Sₙ(t)`, and `Sₙ(t) ≤ 4 Sₙ₊₁'(t)`. -/
private theorem eval_expLaguerreSection_bounds {n : ℕ} {t : ℝ} (ht : 4 * (n : ℝ) + 2 ≤ t) :
    0 < (expLaguerreSection n).eval t ∧
      3 * (n + 1) * ((expLaguerreSection (n + 1)).eval t - (expLaguerreSection n).eval t) ≤
        (t - 2 * n - 1) * (expLaguerreSection n).eval t ∧
      (expLaguerreSection n).eval t ≤ 4 * (derivative (expLaguerreSection (n + 1))).eval t := by
  have hpos {k : ℕ} (hk : k ≤ n + 1) : 0 < (-1) ^ k * (laguerre 0 k).eval t := by
    have hk' : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
    exact neg_one_pow_mul_eval_laguerre_pos neg_one_lt_zero k (by linarith)
  have h0 := hpos n.le_succ
  have hlast := last_le_eval_expLaguerreSection fun k hk ↦ (hpos (hk.trans n.le_succ)).le
  refine ⟨(mul_pos (by positivity) h0).trans_le hlast, ?_, ?_⟩
  · rw [expLaguerreSection_succ, eval_add, add_sub_cancel_left, eval_mul, eval_C,
      neg_one_div_three_pow]
    calc 3 * (n + 1) * (4 / 3 * ((1 / 3) ^ (n + 1) * (-1) ^ (n + 1)) * (laguerre 0 (n + 1)).eval t)
        = 4 / 3 * (1 / 3) ^ n *
          ((n + 1) * ((-1) ^ (n + 1) * (laguerre 0 (n + 1)).eval t)) := by ring
      _ ≤ 4 / 3 * (1 / 3) ^ n * ((t - 2 * n - 1) * ((-1) ^ n * (laguerre 0 n).eval t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using succ_mul_neg_one_pow_mul_eval_laguerre_succ_le neg_one_lt_zero.le n
            (x := t) (by linarith)
      _ = (t - 2 * n - 1) * (4 / 3 * (1 / 3) ^ n * ((-1) ^ n * (laguerre 0 n).eval t)) := by ring
      _ ≤ (t - 2 * n - 1) * (expLaguerreSection n).eval t := by
          gcongr
          linarith [n.cast_nonneg (α := ℝ)]
  · -- `4 Sₙ₊₁' - Sₙ = (4/3) 3^{-(n+1)} (-1) ^ n Lₙ^{(1)}`, and
    -- `t (-1) ^ n Lₙ^{(1)}(t) = (n + 1) (aₙ + aₙ₊₁)`.
    have hX := congrArg (eval t) (X_mul_laguerre_add_one (0 : ℝ) n)
    have hL := congrArg (eval t) (laguerre_add_one_sub (0 : ℝ) n)
    simp only [zero_add, add_zero, eval_mul, eval_sub, eval_X, eval_C, nsmul_eq_mul,
      eval_add, eval_natCast, eval_one, Nat.cast_add, Nat.cast_one] at hX hL
    have hL₁ : 0 ≤ (-1) ^ n * (laguerre 1 n).eval t := by
      refine nonneg_of_mul_nonneg_right (b := (-1) ^ n * (laguerre 1 n).eval t) (a := t) ?_
        (by linarith [n.cast_nonneg (α := ℝ)])
      have : 0 ≤ (n + 1) * ((-1) ^ n * (laguerre 0 n).eval t +
          (-1) ^ (n + 1) * (laguerre 0 (n + 1)).eval t) := by
        have := hpos le_rfl
        positivity
      convert this using 1
      linear_combination (-1) ^ n * hX
    rw [derivative_expLaguerreSection, eval_sub, eval_mul, eval_mul, eval_C, eval_C,
      expLaguerreSection_succ, eval_add, eval_mul, eval_C, hL, neg_one_div_three_pow]
    have hq := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / 9 * (1 / 3) ^ n) hL₁
    linear_combination hq

/-- If `1 - √2 / 3 ≤ (2/3) 3^{-n} e^{t/4}` with `n ≥ 1`, then `t` is so large that
`4 n - 2 ≤ t`, and `t - 2 n + 1 ≤ 3 √2 n 3^{-n} e^{t/4}`. -/
private theorem bounds_of_le_exp {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 1 - √2 / 3 ≤ 2 / 3 * (1 / 3) ^ n * exp (t / 4)) :
    4 * (n : ℝ) - 2 ≤ t ∧ t - 2 * n + 1 ≤ 3 * √2 * n * ((1 / 3) ^ n * exp (t / 4)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs₁ : 1.414 ≤ √2 := le_trans (by norm_num) sqrt_two_gt_d6.le
  have hs₂ : √2 ≤ 1.415 := sqrt_two_lt_d6.le.trans (by norm_num)
  have hlog₁ : 1.0986 < log 3 := (by norm_num : (1.0986 : ℝ) < 1.0986122885).trans log_three_gt_d9
  have hlog₂ : log 3 < 1.0987 := log_three_lt_d9.trans (by norm_num)
  -- `y = 3^{-n} e^{t/4} = e^s` with `s = t / 4 - n log 3`, and `1 - 1 / y ≤ s ≤ y - 1`.
  have hy : (1 / 3) ^ n * exp (t / 4) = exp (t / 4 - n * log 3) := by
    rw [exp_sub, exp_natCast_mul, exp_log three_pos, one_div_pow, one_div_mul_eq_div]
  rw [mul_assoc, hy] at ht
  rw [hy]
  set s := t / 4 - n * log 3 with hs
  set y := exp s
  have hy₁ : 0.79 ≤ y := by linarith
  have hsy : s + 1 ≤ y := add_one_le_exp s
  have hys : 1 - s ≤ 1.27 := by
    have h1 : -s + 1 ≤ exp (-s) := add_one_le_exp (-s)
    have h2 : exp (-s) ≤ 1.27 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      exact le_trans (by norm_num) hy₁
    linarith
  have hnl₁ : n * 1.0986 ≤ n * log 3 := by gcongr
  have hnl₂ : n * log 3 ≤ n * 1.0987 := by gcongr
  refine ⟨by linarith, ?_⟩
  have h1y : y - 0.79 ≤ n * (y - 0.79) := le_mul_of_one_le_left (by linarith) hn'
  have hsny : 1.414 * (n * y) ≤ √2 * (n * y) := by gcongr
  nlinarith

/-- If `1 - √2 / 3 ≤ (2/3) 3^{-(n+1)} e^{T/4}`, then `Sₙ₊₁(s) (e^{-s/4} + √2 / 3 ^ (n + 1))`
increases with `s` for `s ≥ T`. -/
private theorem monotoneOn_eval_expLaguerreSection_mul (n : ℕ) {T : ℝ}
    (hT : 1 - √2 / 3 ≤ 2 / 3 * (1 / 3) ^ (n + 1) * exp (T / 4)) :
    MonotoneOn (fun s ↦ (expLaguerreSection (n + 1)).eval s *
      (exp (-(s / 4)) + √2 * (1 / 3) ^ (n + 1))) (Set.Ici T) := by
  have hderiv (s : ℝ) := ((expLaguerreSection (n + 1)).hasDerivAt s).fun_mul
    ((((hasDerivAt_id' s).div_const 4).fun_neg.exp).add_const (√2 * (1 / 3) ^ (n + 1)))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ ?_
  have hTs : T ≤ s := interior_subset hs
  obtain ⟨hs₁, hs₂⟩ := bounds_of_le_exp (Nat.le_add_left 1 n) (hT.trans
    (by gcongr : _ ≤ 2 / 3 * (1 / 3) ^ (n + 1) * exp (s / 4)))
  push_cast at hs₁ hs₂
  obtain ⟨h0, h1, h2⟩ := eval_expLaguerreSection_bounds (n := n) (t := s) (by linarith)
  have he := exp_pos (-(s / 4))
  have hn : (0 : ℝ) < 3 * (n + 1) := by positivity
  set ε := √2 * (1 / 3) ^ (n + 1) with hε
  have hε₀ : 0 < ε := by positivity
  have hexp : exp (-(s / 4)) * exp (s / 4) = 1 := by rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]
  have h3 : (s - 2 * n - 1) * exp (-(s / 4)) ≤ 3 * (n + 1) * ε := by
    calc (s - 2 * n - 1) * exp (-(s / 4))
        ≤ 3 * √2 * (n + 1) * ((1 / 3) ^ (n + 1) * exp (s / 4)) * exp (-(s / 4)) := by
          gcongr
          linarith
      _ = 3 * (n + 1) * ε := by
          rw [hε]
          linear_combination
            3 * √2 * (n + 1) * (1 / 3) ^ (n + 1) * hexp
  have h4 : ((expLaguerreSection (n + 1)).eval s - (expLaguerreSection n).eval s) *
      exp (-(s / 4)) ≤ ε * (expLaguerreSection n).eval s := by
    refine le_of_mul_le_mul_left ?_ hn
    linarith [mul_le_mul_of_nonneg_right h1 he.le, mul_le_mul_of_nonneg_right h3 h0.le]
  linarith [mul_le_mul_of_nonneg_right h2 (add_pos he hε₀).le]

/-- If `1 - √2 / 3 ≤ (2/3) 3^{-(n+1)} e^{t/4}`, then `Sₙ₊₁(t)` is positive and
`1 / Sₙ₊₁(t) ≤ e^{-t/4} + √2 / 3 ^ (n + 1)`. -/
private theorem one_div_eval_expLaguerreSection_le {n : ℕ} {t : ℝ}
    (ht : 1 - √2 / 3 ≤ 2 / 3 * (1 / 3) ^ (n + 1) * exp (t / 4)) :
    0 < (expLaguerreSection (n + 1)).eval t ∧
      1 / (expLaguerreSection (n + 1)).eval t ≤ exp (-(t / 4)) + √2 * (1 / 3) ^ (n + 1) := by
  have hsq : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  -- `T` is the point where equality holds in the hypothesis.
  obtain ⟨T, hT⟩ : ∃ T : ℝ, 2 / 3 * (1 / 3) ^ (n + 1) * exp (T / 4) = 1 - √2 / 3 := by
    refine ⟨4 * log ((1 - √2 / 3) / (2 / 3 * (1 / 3) ^ (n + 1))), ?_⟩
    rw [mul_div_cancel_left₀ _ four_ne_zero,
      exp_log (div_pos (by linarith [sqrt_two_lt_d6]) (by positivity)),
      mul_div_cancel₀ _ (by positivity)]
  have hTt : T ≤ t := by
    have h := le_of_mul_le_mul_left (hT.trans_le ht) (by positivity)
    linarith [exp_le_exp.1 h]
  have hT0 : 0 ≤ T := by
    have h := (bounds_of_le_exp (Nat.le_add_left 1 n) hT.ge).1
    push_cast at h
    linarith [n.cast_nonneg (α := ℝ)]
  have hexp : exp (-(T / 4)) * exp (T / 4) = 1 := by rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]
  have hone : 1 ≤ (expLaguerreSection (n + 1)).eval T *
      (exp (-(T / 4)) + √2 * (1 / 3) ^ (n + 1)) := by
    calc 1 = √2 / 3 * exp (T / 4) * (exp (-(T / 4)) + √2 * (1 / 3) ^ (n + 1)) := by
          linear_combination -(√2 / 3) * hexp - √2 * √2 / 2 * hT -
            (1 - √2 / 3) / 2 * hsq
      _ ≤ _ := by
          gcongr
          exact (le_eval_expLaguerreSection_and_abs_sub_le hT0 hT.le).1
  have hle := hone.trans (monotoneOn_eval_expLaguerreSection_mul n hT.ge Set.self_mem_Ici hTt hTt)
  have hS : 0 < (expLaguerreSection (n + 1)).eval t :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hle) (by positivity)
  exact ⟨hS, (div_le_iff₀' hS).2 hle⟩

/-! ### The error of best approximation -/

/-- The reciprocal of `Sₙ₊₁(t)` approximates `e^{-t/4}` within `√2 / 3 ^ (n + 1)` for `t ≥ 0`. -/
private theorem abs_exp_neg_sub_one_div_eval_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    |exp (-(t / 4)) - 1 / (expLaguerreSection (n + 1)).eval t| ≤ √2 * (1 / 3) ^ (n + 1) := by
  rcases le_total (2 / 3 * (1 / 3) ^ (n + 1) * exp (t / 4)) (1 - √2 / 3) with h | h
  · exact (le_eval_expLaguerreSection_and_abs_sub_le ht h).2
  obtain ⟨hS, hle⟩ := one_div_eval_expLaguerreSection_le h
  have hS' := one_div_pos.2 hS
  refine abs_sub_le_iff.2 ⟨?_, by linarith⟩
  -- Here `e^{-t/4}` itself is at most `√2 / 3 ^ (n + 1)`.
  have hsmall : exp (-(t / 4)) ≤ √2 * (1 / 3) ^ (n + 1) := by
    refine le_of_mul_le_mul_right ?_ (exp_pos (t / 4))
    rw [exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]
    nlinarith [sqrt_two_gt_d6, sqrt_two_lt_d6]
  linarith

/-- **Schönhage's upper bound**: the error of best uniform approximation of `e^{-x}` on `[0, ∞)`
by rational functions of type `(m, n)` is at most `√2 / 3 ^ n`, for every numerator degree `m`. For
`m = 0` these are the reciprocals of polynomials of degree at most `n`, and the zero function. -/
theorem three_pow_mul_expDecayError_le (m n : ℕ) : 3 ^ n * expDecayError m n ≤ √2 := by
  suffices h : expDecayError m n ≤ √2 * (1 / 3) ^ n by
    rwa [one_div_pow, mul_one_div, le_div_iff₀' (by positivity)] at h
  rcases n with - | n
  · rw [pow_zero, mul_one]
    exact (expDecayError_le_one m 0).trans (one_le_sqrt.2 one_le_two)
  refine expDecayError_le_of_eval_div (p := 1)
    (q := (expLaguerreSection (n + 1)).comp (C 4 * X)) (by simp) ?_ fun x hx ↦ ?_
  · rw [natDegree_comp, natDegree_C_mul_X 4 four_ne_zero, mul_one]
    exact natDegree_expLaguerreSection_le _
  · have h := abs_exp_neg_sub_one_div_eval_le (n := n) (mul_nonneg zero_le_four hx)
    rw [mul_div_cancel_left₀ x four_ne_zero] at h
    simpa using h

end TauCeti
