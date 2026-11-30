/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Exact Taylor integral remainder for the exponential function

For any order `n : ℕ` and any complex or real argument, the difference between `exp` and its
degree-`n` Taylor partial sum `∑ k ∈ range (n + 1), z ^ k / k!` equals the scaled integral
`z ^ (n + 1) / n! * ∫ s in 0..1, (1 - s) ^ n * exp (z * s)`. This specializes Mathlib's
`taylor_integral_remainder` to `s ↦ exp (z * s)` on `[0, 1]`.

## Main results

* `Complex.exp_sub_sum_range_succ_eq_integral`: exact integral remainder for `Complex.exp`.
* `Complex.exists_norm_exp_I_mul_add_sub_le`: mixed third-order remainder bound for
  `exp (I * α * x + α ^ 2 / 2 * a)`.
* `Real.exp_sub_sum_range_succ_eq_integral`: exact integral remainder for `Real.exp`.
* `Real.sum_le_exp_of_even`: since the remainder after a partial sum with an even number of terms
  carries an even power of `x`, such partial sums lie below `exp x` for every real `x`.
* `Real.one_add_add_sq_div_two_mul_le_exp_of_neg_le`: if `-c ≤ x`, then
  `1 + x + x ^ 2 / 2 * (1 - c / 3) ≤ exp x`, the lower companion of Bernstein's bound
  `Real.exp_le_one_add_add_sq_div_of_le`.
-/

public section

noncomputable section

open Set
open scoped Nat

namespace Complex

private theorem iteratedDerivWithin_Icc_cexp_mul_ofReal (z : ℂ) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun t : ℝ => cexp (z * t)) (Icc 0 1) s = z ^ k * cexp (z * s) := by
  have hc : ContDiffAt ℝ k (fun t : ℝ => cexp (z * t)) s :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hc hs,
    TauCeti.iteratedDeriv_cexp_const_mul_ofReal]

/-- Exact integral remainder for the partial sums of `Complex.exp` at any order `n` and `z ∈ ℂ`:
`e^z - ∑_{k ≤ n} z^k / k! = z^{n + 1} / n! * ∫₀¹ (1 - s)^n e^{z s} ds`. -/
theorem exp_sub_sum_range_succ_eq_integral (n : ℕ) (z : ℂ) :
    exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ) =
      z ^ (n + 1) / (n ! : ℂ) * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s) := by
  let f : ℝ → ℂ := fun s => cexp (z * s)
  have hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc 0 1) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffOn
  have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := 1) (n := n) hf
  rw [Set.uIcc_of_le zero_le_one] at hrem
  have hf1 : f 1 = exp z := by simp [f]
  have hpoly : taylorWithinEval f n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), z ^ k / (k ! : ℂ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd0 : iteratedDerivWithin k f (Icc 0 1) 0 = z ^ k := by
      simpa using iteratedDerivWithin_Icc_cexp_mul_ofReal z k
        (left_mem_Icc.mpr zero_le_one)
    rw [hd0, sub_zero, one_pow, mul_one, Complex.real_smul]
    push_cast
    rw [inv_mul_eq_div]
  have hint : (∫ s in (0 : ℝ)..1,
        ((1 - s) ^ n / (n ! : ℝ)) • iteratedDerivWithin (n + 1) f (Icc 0 1) s) =
      z ^ (n + 1) / (n ! : ℂ) * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) ^ n * exp (z * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [iteratedDerivWithin_Icc_cexp_mul_ofReal z (n + 1) hs, Complex.real_smul]
    push_cast
    ring
  rw [hf1, hpoly, hint] at hrem
  exact hrem

/-- Mixed third-order remainder bound for `exp (I * α * x + α ^ 2 / 2 * a)` around `0`:
for `|x| ≤ B` and `0 ≤ a ≤ L`, subtracting `1 + I * α * x + α ^ 2 / 2 * (a - x ^ 2)` leaves
remainder at most `K * (|x| ^ 3 + |x| * a + a ^ 2)` for a constant `K ≥ 0` depending only on `α`,
`B`, and `L`. -/
theorem exists_norm_exp_I_mul_add_sub_le (α B : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x a : ℝ}, |x| ≤ B → 0 ≤ a → a ≤ L →
      ‖exp (I * α * x + ((α ^ 2 / 2 * a : ℝ) : ℂ)) - 1 -
          (I * α * x + ((α ^ 2 / 2 : ℝ) : ℂ) * ((a - x ^ 2 : ℝ) : ℂ))‖ ≤
        K * (|x| ^ 3 + |x| * a + a ^ 2) := by
  let Ke := Real.exp (|α| * B + α ^ 2 / 2 * L); let c₃ := |α| ^ 3 / 2; let c₄ := |α| ^ 4 / 8
  let c₁ := 4 * |α| ^ 3 * Ke; let c₂ := 4 * (α ^ 2 / 2) ^ 3 * L * Ke
  refine ⟨c₁ + c₂ + c₃ + c₄, by positivity, fun {x a} hxB ha0 haL ↦ ?_⟩
  let w : ℂ := I * α * x + ((α ^ 2 / 2 * a : ℝ) : ℂ); let u := |α| * |x|; let v := α ^ 2 / 2 * a
  have hw : ‖w‖ ≤ u + v := (norm_add_le _ _).trans_eq <| by simp [u, v, ha0]
  have hrem : ‖exp w - ∑ j ∈ Finset.range 3, w ^ j / j.factorial‖ ≤ 4 * (u ^ 3 + v ^ 3) * Ke :=
    (norm_exp_sub_sum_le_norm_mul_exp w 3).trans <| (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hw 3) (Real.exp_le_exp.2 (hw.trans (by
        dsimp only [u, v]; gcongr))) (Real.exp_pos _).le (by positivity)).trans <|
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u - v), show 0 ≤ u + v by positivity])
        (by positivity)
  have hmid : ‖I * ((α ^ 3 / 2 * x * a : ℝ) : ℂ) + ((α ^ 4 / 8 * a ^ 2 : ℝ) : ℂ)‖ ≤
      c₃ * |x| * a + c₄ * a ^ 2 := (norm_add_le _ _).trans_eq <| by simp [c₃, c₄, abs_of_nonneg ha0]
  have hexp : exp w - 1 - (I * α * x + ((α ^ 2 / 2 : ℝ) : ℂ) * ((a - x ^ 2 : ℝ) : ℂ)) =
      (exp w - ∑ j ∈ Finset.range 3, w ^ j / j.factorial) +
        (I * ((α ^ 3 / 2 * x * a : ℝ) : ℂ) + ((α ^ 4 / 8 * a ^ 2 : ℝ) : ℂ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, w]
    push_cast; linear_combination ((α * x : ℂ) ^ 2 / 2) * I_sq
  have ha3 : a ^ 3 ≤ L * a ^ 2 := by rw [pow_succ, mul_comm]; gcongr
  refine hexp ▸ (norm_add_le _ _).trans ((add_le_add hrem hmid).trans <|
    le_trans (b := c₁ * |x| ^ 3 + c₂ * a ^ 2 + c₃ * |x| * a + c₄ * a ^ 2) ?_
      (sub_nonneg.1 ((by positivity : 0 ≤ (c₂ + c₃ + c₄) * |x| ^ 3 +
        (c₁ + c₂ + c₄) * (|x| * a) + (c₁ + c₃) * a ^ 2).trans_eq <| by ring)))
  simp only [u, v, mul_pow, c₁, c₂]
  linarith [show 4 * (|α| ^ 3 * |x| ^ 3 + (α ^ 2 / 2) ^ 3 * a ^ 3) * Ke ≤
      4 * (|α| ^ 3 * |x| ^ 3 + (α ^ 2 / 2) ^ 3 * (L * a ^ 2)) * Ke by gcongr]

end Complex

namespace Real

/-- Exact integral remainder for the partial sums of `Real.exp` at any order `n` and `x ∈ ℝ`:
`e^x - ∑_{k ≤ n} x^k / k! = x^{n + 1} / n! * ∫₀¹ (1 - s)^n e^{x s} ds`. -/
theorem exp_sub_sum_range_succ_eq_integral (n : ℕ) (x : ℝ) :
    Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k ! : ℝ) =
      x ^ (n + 1) / (n ! : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) ^ n * Real.exp (x * s) := by
  apply Complex.ofReal_inj.mp
  push_cast [Complex.ofReal_exp]
  rw [Complex.exp_sub_sum_range_succ_eq_integral, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  push_cast [Complex.ofReal_exp]
  rfl

/-- A partial sum of the exponential series with an even number of terms lies below `exp x` for
every real `x`; for `0 ≤ x` every partial sum does (`Real.sum_le_exp_of_nonneg`). -/
theorem sum_le_exp_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    ∑ i ∈ Finset.range n, x ^ i / i ! ≤ exp x := by
  cases n with
  | zero => simpa using (exp_pos x).le
  | succ n =>
    have h := exp_sub_sum_range_succ_eq_integral n x
    have hint : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ n * exp (x * s) :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (pow_nonneg (by linarith [hs.2]) _) (exp_pos _).le
    have := mul_nonneg (div_nonneg (hn.pow_nonneg x) (Nat.cast_nonneg n !)) hint
    linarith

/-- If `-c ≤ x`, then `1 + x + x ^ 2 / 2 * (1 - c / 3) ≤ exp x`. Only a lower bound on `x` is
needed. This is the lower companion of `Real.exp_le_one_add_add_sq_div_of_le`, and gives lower
bounds for moment-generating functions of variables bounded below. -/
theorem one_add_add_sq_div_two_mul_le_exp_of_neg_le {x c : ℝ} (hxc : -c ≤ x) :
    1 + x + x ^ 2 / 2 * (1 - c / 3) ≤ exp x := by
  have h := sum_le_exp_of_even (n := 4) (by decide) x
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg (sq_nonneg x) (neg_le_iff_add_nonneg.1 hxc)]

end Real

end
