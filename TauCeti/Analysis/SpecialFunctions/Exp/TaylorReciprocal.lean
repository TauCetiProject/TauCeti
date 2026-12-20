/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.RationalDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.PowerSeries.Exp.Trunc

/-!
# Reciprocals of Taylor sections of the exponential

For `x ≥ 0` the reciprocal of the Taylor section `S_n(x) = ∑_{k ≤ n} x ^ k / k!` approximates
`e^{-x}` with an error of at most `2 ^ (-n)`, uniformly on the half-line `[0, ∞)`. Hence
`e^{-x}` is approximated geometrically fast on `[0, ∞)` by reciprocals of polynomials, although
polynomials themselves do not approximate it there.

## Main results

* `TauCeti.abs_exp_neg_sub_inv_sum_le`: `|e^{-x} - 1 / S_n(x)| ≤ (1 / 2) ^ n` for `x ≥ 0`.
* `TauCeti.expDecayError_le_half_pow`: the error `E_{mn}(e^{-x})` of best rational approximation of
  type `(m, n)` on `[0, ∞)` is at most `(1 / 2) ^ n`, for all `m` and `n`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5, (5.10), p. 140.
-/

public section

open Polynomial

namespace TauCeti

/-- The value at `x` of the Taylor section of degree `n` of the exponential series. -/
private theorem eval_trunc_exp (n : ℕ) (x : ℝ) :
    ((PowerSeries.exp ℝ).trunc (n + 1)).eval x =
      ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
  simpa [div_eq_inv_mul] using eval_trunc_rescale_exp 1 x (n + 1)

/-- The Taylor sections of the exponential series are positive on `[0, ∞)`. -/
private theorem eval_trunc_exp_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((PowerSeries.exp ℝ).trunc (n + 1)).eval x := by
  have h : 1 ≤ ((PowerSeries.exp ℝ).trunc (n + 1)).eval x := by
    simpa using one_le_eval_trunc_rescale_exp (z := (1 : ℝ)) (by rwa [one_mul]) n
  exact zero_lt_one.trans_le h

/-- For `x ≥ 0`, the remainder `e^x - S_n(x)` of the Taylor section `S_n` of degree `n` of the
exponential function is at most `e^x S_n(x) / 2 ^ n`. -/
private theorem two_pow_mul_exp_sub_eval_trunc_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 ^ n * (Real.exp x - ((PowerSeries.exp ℝ).trunc (n + 1)).eval x) ≤
      Real.exp x * ((PowerSeries.exp ℝ).trunc (n + 1)).eval x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    -- The difference `f` of the two sides is `1` at `0`, and by the induction hypothesis its
    -- derivative is nonnegative on `[0, ∞)`, because `S_{n+1}' = S_n`.
    set P := (PowerSeries.exp ℝ).trunc (n + 1) with hP
    set Q := (PowerSeries.exp ℝ).trunc (n + 1 + 1) with hQ
    have hQ' : derivative Q = P := by
      rw [hQ, ← PowerSeries.trunc_derivative, PowerSeries.derivative_exp]
    have hPQ {y : ℝ} (hy : 0 ≤ y) : P.eval y ≤ Q.eval y := by
      rw [hP, hQ, eval_trunc_exp, eval_trunc_exp, Finset.sum_range_succ _ (n + 1)]
      exact le_add_of_nonneg_right (by positivity)
    let f : ℝ → ℝ := fun y ↦ Real.exp y * Q.eval y - 2 ^ (n + 1) * (Real.exp y - Q.eval y)
    have hf (y : ℝ) : HasDerivAt f (Real.exp y * Q.eval y + Real.exp y * P.eval y -
        2 ^ (n + 1) * (Real.exp y - P.eval y)) y := by
      have hQy := Q.hasDerivAt y
      rw [hQ'] at hQy
      exact ((Real.hasDerivAt_exp y).mul hQy).sub
        (((Real.hasDerivAt_exp y).sub hQy).const_mul _)
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hf y).hasDerivWithinAt) fun y hy ↦ ?_
      have hy0 : 0 ≤ y := interior_subset hy
      have h := mul_le_mul_of_nonneg_left (hPQ hy0) (Real.exp_pos y).le
      rw [pow_succ]
      linarith [ih hy0]
    have h0 : f 0 = 1 := by
      have hQ0 : Q.eval 0 = 1 := by simp [hQ, eval_trunc_exp, Finset.sum_range_succ']
      simp [f, hQ0]
    have h := hmono Set.self_mem_Ici hx hx
    rw [h0] at h
    exact sub_nonneg.1 (zero_le_one.trans h)

/-- For `x ≥ 0` the reciprocal of the Taylor section `∑_{k ≤ n} x ^ k / k!` of degree `n` of the
exponential function approximates `e^{-x}` with an error of at most `(1 / 2) ^ n`. -/
theorem abs_exp_neg_sub_inv_sum_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 / ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)| ≤
      (1 / 2 : ℝ) ^ n := by
  have h := two_pow_mul_exp_sub_eval_trunc_le n hx
  have hpos := eval_trunc_exp_pos n hx
  have hle := Real.sum_le_exp_of_nonneg hx (n + 1)
  rw [← eval_trunc_exp] at hle ⊢
  rw [Real.exp_neg, ← one_div, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hpos hle)),
    div_sub_div _ _ hpos.ne' (Real.exp_ne_zero x), one_div_pow,
    div_le_div_iff₀ (mul_pos hpos (Real.exp_pos x)) (by positivity)]
  linarith

/-- The error of best uniform approximation of `e^{-x}` on `[0, ∞)` by rational functions of type
`(m, n)` is at most `(1 / 2) ^ n`, for every numerator degree `m`. -/
theorem expDecayError_le_half_pow (m n : ℕ) : expDecayError m n ≤ (1 / 2 : ℝ) ^ n := by
  set P := (PowerSeries.exp ℝ).trunc (n + 1) with hP
  have hPx {x : ℝ} (hx : 0 ≤ x) : P.eval x ≠ 0 := (eval_trunc_exp_pos n hx).ne'
  have hP0 : P ≠ 0 := fun h ↦ hPx le_rfl (by rw [h, eval_zero])
  refine expDecayError_le
    (r := algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) P) ?_ ?_ fun x hx ↦ ?_
  · exact (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (RatFunc.num_div_dvd 1 hP0))).trans_le
      m.zero_le
  · exact (natDegree_le_of_dvd (RatFunc.denom_div_dvd 1 P) hP0).trans
      (Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ n))
  · rw [← RatFunc.eval_id_eq_div, RingHom.eval_algebraMap_div_algebraMap _
      (by rw [eval₂_id]; exact hPx hx), eval₂_id, eval₂_id, eval_one, hP, eval_trunc_exp]
    exact abs_exp_neg_sub_inv_sum_le n hx

end TauCeti
