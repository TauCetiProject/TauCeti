/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.RationalDecay.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.SpecialFunctions.Laguerre.ExpLeastSquares

/-!
# Schönhage's lower bound for reciprocals of polynomials approximating `e^{-x}`

The error `E_{0n}(e^{-x})` of best uniform approximation of `e^{-x}` on `[0, ∞)` by reciprocals of
polynomials of degree at most `n` is at least `3^{-n} / (12 √(n + 3 / 2))`. This is the lower half
of a theorem of Schönhage: the error decays like `3^{-n}`, up to a factor of the order of `√n`.

After the substitution `x = t / 4`, suppose that `1 / q` approximates `e^{-t/4}` within `ε`. As long
as `e^{-t/4} ≥ 2 ε`, say for `0 ≤ t ≤ a`, the weighted error `e^{-t/2} |e^{t/4} - q(t)|` is at most
`2 ε`, so the square error `∫ e^{-t} (e^{t/4} - q(t))² dt` over `[0, a]` is at most `4 ε² a`. On the
other hand it is at least `2 / 3^{2n+2} - 2 e^{-a/2}`
(`Polynomial.pow_div_le_integral_exp_neg_mul_sq_exp_mul_sub_eval_add`). The bound follows on taking
`a = (4 n + 6) log 3`.

The substitution, the weight and the choice of `a` are those of Braess. He controls the
approximation beyond `a` through the alternation of a weighted best uniform approximation on
`[0, a]`; here a best least-squares approximation on `[0, a]` takes its place.

## Main results

* `TauCeti.one_div_le_three_pow_mul_expDecayError_zero`:
  `1 / (12 √(n + 3 / 2)) ≤ 3 ^ n E_{0n}(e^{-x})`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5, Theorem 5.3, (5.11), p. 140, proof pp. 140–143.
-/

public section

open Polynomial

namespace TauCeti

/-- If `w` is within `ε` of `u` and `2 ε ≤ u`, then `u² |u⁻¹ - w⁻¹| ≤ 2 ε`, in squared form. -/
private theorem pow_four_mul_sq_inv_sub_inv_le {u w ε : ℝ} (hε : 2 * ε ≤ u) (h : |u - w| ≤ ε) :
    u ^ 4 * (u⁻¹ - w⁻¹) ^ 2 ≤ 4 * ε ^ 2 := by
  have hu : 0 ≤ u := by linarith [(abs_nonneg _).trans h]
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_pow four_ne_zero, zero_mul]
    positivity
  have hw : u / 2 ≤ w := by linarith [(abs_le.1 h).2]
  have hw0 : 0 < w := (half_pos hu).trans_le hw
  have hquot : u / w ≤ 2 := (div_le_iff₀ hw0).2 (by linarith)
  calc u ^ 4 * (u⁻¹ - w⁻¹) ^ 2 = (u / w * |u - w|) ^ 2 := by
        rw [mul_pow, sq_abs]
        field_simp
        ring
    _ ≤ (2 * ε) ^ 2 := by gcongr
    _ = 4 * ε ^ 2 := by ring

/-- If `c / d` approximates `e^{-x}` within `ε` on `[0, a / 4]` and `2 ε ≤ e^{-a/4}`, then the
polynomial `q(t) = d(t / 4) / c` satisfies `∫ t in 0..a, e^{-t} (e^{t/4} - q(t))² dt ≤ 4 ε² a`. -/
private theorem integral_exp_neg_mul_sq_exp_sub_le {c a ε : ℝ} {d : ℝ[X]} (ha : 0 ≤ a)
    (hε : 2 * ε ≤ Real.exp (-(a / 4)))
    (h : ∀ x ∈ Set.Icc 0 (a / 4), |Real.exp (-x) - c / d.eval x| ≤ ε) :
    ∫ t in (0)..a, Real.exp (-t) *
      (Real.exp (1 / 4 * t) - (C c⁻¹ * d.comp (C (1 / 4) * X)).eval t) ^ 2 ≤ 4 * ε ^ 2 * a := by
  calc _ ≤ ∫ _ in (0)..a, 4 * ε ^ 2 := by
        refine intervalIntegral.integral_mono_on ha
          (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
          fun t ht ↦ ?_
        have ht4 : 1 / 4 * t ∈ Set.Icc 0 (a / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hu : Real.exp (-t) = Real.exp (-(1 / 4 * t)) ^ 4 := by
          rw [← Real.exp_natCast_mul]
          ring_nf
        have hv : Real.exp (1 / 4 * t) = (Real.exp (-(1 / 4 * t)))⁻¹ := by
          rw [Real.exp_neg, inv_inv]
        have hq : (C c⁻¹ * d.comp (C (1 / 4) * X)).eval t = (c / d.eval (1 / 4 * t))⁻¹ := by
          simp [div_eq_inv_mul]
        rw [hu, hv, hq]
        exact pow_four_mul_sq_inv_sub_inv_le
          (hε.trans (Real.exp_le_exp.2 (neg_le_neg ht4.2))) (h _ ht4)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- The lower bound for the weighted square error of `e^{t/4}` on `[0, a]`. -/
private theorem two_div_three_pow_le_integral_add {n : ℕ} {a : ℝ} {q : ℝ[X]} (ha : 0 ≤ a)
    (hq : q.natDegree ≤ n) :
    2 / 3 ^ (2 * n + 2) ≤ (∫ t in (0)..a, Real.exp (-t) *
      (Real.exp (1 / 4 * t) - q.eval t) ^ 2) + 2 * Real.exp (-(a / 2)) := by
  have hle := pow_div_le_integral_exp_neg_mul_sq_exp_mul_sub_eval_add
    (r := 1 / 4) (by norm_num) (by norm_num) ha hq
  have h1 : (1 / 4 / (1 - 1 / 4) : ℝ) ^ (2 * n + 2) / (1 - 2 * (1 / 4)) = 2 / 3 ^ (2 * n + 2) := by
    norm_num [div_pow]
    ring
  have h2 : Real.exp (-(1 - 2 * (1 / 4)) * a) / (1 - 2 * (1 / 4)) =
      2 * Real.exp (-(a / 2)) := by
    rw [show -(1 - 2 * (1 / 4)) * a = -(a / 2) by ring]
    ring
  rwa [h1, h2] at hle

/-- **Schönhage's lower bound**: the error of best uniform approximation of `e^{-x}` on `[0, ∞)`
by reciprocals of polynomials of degree at most `n` is at least
`3^{-n} / (12 √(n + 3 / 2))`. -/
theorem one_div_le_three_pow_mul_expDecayError_zero (n : ℕ) :
    1 / (12 * √((n : ℝ) + 3 / 2)) ≤ 3 ^ n * expDecayError 0 n := by
  rw [← div_le_iff₀' (by positivity)]
  refine le_expDecayError fun ε r hnum hden _ hr ↦ ?_
  rw [div_le_iff₀' (by positivity)]
  by_contra! hlt
  set N : ℝ := n + 3 / 2 with hN
  have hN0 : 3 / 2 ≤ N := by simp [hN]
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hr 0 le_rfl)
  -- `y = 3 ^ n ε` satisfies `144 N y² < 1`.
  have hy : 144 * N * (3 ^ n * ε) ^ 2 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    calc 144 * N * (3 ^ n * ε) ^ 2 = (3 ^ n * ε * (12 * √N)) ^ 2 := by
          rw [mul_pow _ (12 * √N), mul_pow 12, Real.sq_sqrt (by positivity)]
          ring
      _ < 1 := pow_lt_one₀ (by positivity) hlt two_ne_zero
  -- At `a = 4 N log 3` the exponential `e^{-a/2}` is `3^{-(2n+3)}`.
  have hexp : Real.exp (-(4 * N * Real.log 3 / 2)) = 1 / 3 ^ (2 * n + 3) := by
    rw [Real.exp_neg, one_div, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    push_cast [hN]
    ring_nf
  have hsmall : 2 * ε ≤ Real.exp (-(4 * N * Real.log 3 / 4)) := by
    refine (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).1 ?_
    have hsq : Real.exp (-(4 * N * Real.log 3 / 4)) ^ 2 =
        Real.exp (-(4 * N * Real.log 3 / 2)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hsq, hexp, le_div_iff₀ (by positivity)]
    calc (2 * ε) ^ 2 * 3 ^ (2 * n + 3) = 108 * (3 ^ n * ε) ^ 2 := by ring
      _ ≤ 144 * N * (3 ^ n * ε) ^ 2 := by gcongr; linarith
      _ ≤ 1 := hy.le
  have ha : 0 ≤ 4 * N * Real.log 3 := by positivity
  have h := (two_div_three_pow_le_integral_add ha ((natDegree_C_mul_le (r.num.coeff 0)⁻¹ _).trans
    ((natDegree_comp_C_mul_X_le (1 / 4) _).trans hden))).trans
      (add_le_add_left (integral_exp_neg_mul_sq_exp_sub_le ha hsmall fun x hx ↦ by
        have hx := hr x hx.1
        rwa [eq_C_of_natDegree_le_zero hnum, eval_C] at hx) _)
  rw [hexp, ← sub_le_iff_le_add] at h
  -- Multiplied by `9 ^ n`, the inequality reads `4 / 27 ≤ 16 N y² log 3`, so `4 / 3 < log 3`.
  have hlog : 4 / 27 ≤ 16 * (N * (3 ^ n * ε) ^ 2) * Real.log 3 := by
    calc (4 / 27 : ℝ) = (3 ^ n) ^ 2 * (2 / 3 ^ (2 * n + 2) - 2 * (1 / 3 ^ (2 * n + 3))) := by
          field_simp
          ring
      _ ≤ (3 ^ n) ^ 2 * (4 * ε ^ 2 * (4 * N * Real.log 3)) := by gcongr
      _ = _ := by ring
  have hlog3 := Real.log_three_lt_d9
  nlinarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]

end TauCeti
