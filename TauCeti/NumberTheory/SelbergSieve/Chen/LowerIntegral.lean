/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# The integral in Chen's original-family lower estimate

Bound the double integral directly, before replacing it by the logarithmic
expression in (27). With the variables shifted to the unit interval, choose a
polynomial `P` starting at order two and divisible by `(3 + X) * (2 - X)`.
The divisibility cancels both poles of the outer weight. The certificate for
`L = (2 + X) P'` expresses `(1 + X) L' - D` as a sum of nonnegative terms.
Thus `L / D` majorizes `log (1 + x)`, and `P / D` majorizes the inner integral.
The weighted majorant has the polynomial primitive `Q / D`.

To reproduce the certificate, require the degree-12 Bernstein coefficients of
`(1 + X) L' - D` to vanish outside indices 3, 6, 8, 11. These nine linear
conditions determine the nine coefficients of `P / (D X² (3 + X) (2 - X))`.
Clear denominators in both primitives. Only the polynomial identities and the
signs of the four remaining terms enter the proof. The final logarithm bound
is Mathlib's `Real.log_two_gt_d9`.

## References

* J. R. Chen, *On the representation of a large even integer as the sum of a
  prime and the product of at most two primes*, Science in China, Chinese
  edition (1973), pp. 111–128, Lemma 9, pp. 125–127, equations (26)–(27).
* The [Goldbach blueprint](https://subfish-zhou.github.io/goldbach-lean/blueprint/chap-chen.html)
  gives the integral notation `I, J, K` for the two sieve coefficients.
-/

public section

open Real MeasureTheory Set

noncomputable section

namespace TauCeti.SieveWeighted.Chen

/-- The inner integral in the delay functions of the linear sieve. -/
def delayIntegral (u : ℝ) : ℝ :=
  ∫ t : ℝ in 2..u - 1, log (t - 1) / t

/-- The unweighted correction from the lower sieve at level five. -/
def lowerIntegral : ℝ :=
  ∫ u : ℝ in 3..4, delayIntegral u / u

/-- The corresponding integral from the prime-weighted upper sieve. -/
def weightedIntegral : ℝ :=
  ∫ u : ℝ in 3..4, 10 * delayIntegral u / (u * (5 - u))

/-- The defining integral on the first nontrivial range of the delay functions. -/
theorem delayIntegral_def (u : ℝ) :
    delayIntegral u = ∫ t : ℝ in 2..u - 1, log (t - 1) / t := (rfl)

/-- The integral in the base sieve coefficient. -/
theorem lowerIntegral_def :
    lowerIntegral = ∫ u : ℝ in 3..4, delayIntegral u / u := (rfl)

/-- The integral in the prime-weighted coefficient. -/
theorem weightedIntegral_def :
    weightedIntegral = ∫ u : ℝ in 3..4, 10 * delayIntegral u / (u * (5 - u)) := (rfl)

open Polynomial

private def D : ℝ := 360600471792644130432000

private def P : ℝ[X] :=
  C 90150117948161032608000 * X ^ 2
    - C 60100078632107355072000 * X ^ 3
    + C 37562549145067096920000 * X ^ 4
    - C 23999246636875078947840 * X ^ 5
    + C 15737795188789597862400 * X ^ 6
    - C 10144250442954780768000 * X ^ 7
    + C 5810812065885566955600 * X ^ 8
    - C 2440407534034058265600 * X ^ 9
    + C 356203250941493229120 * X ^ 10
    + C 336426270021992304000 * X ^ 11
    - C 174172835320208802000 * X ^ 12

private def L : ℝ[X] := (C 2 + X) * derivative P

private def Q : ℝ[X] :=
  C 2504169943004473128000 * X ^ 3
    + C 2817191185880032269000 * X ^ 4
    - C 751250982901341938400 * X ^ 5
    + C 918762101545638245280 * X ^ 6
    - C 342238841612218100880 * X ^ 7
    + C 287136889277093963415 * X ^ 8
    - C 135878170131125412760 * X ^ 9
    + C 94413331365086013588 * X ^ 10
    - C 38501153425645155000 * X ^ 11
    + C 14514402943350733500 * X ^ 12

private theorem residual (x : ℝ) :
    (1 + x) * (derivative L).eval x - D =
      1631392638714523238400 * x ^ 3 * (1 - x) ^ 9 +
      5223250914643131955200 * x ^ 6 * (1 - x) ^ 6 +
      14123570986864905350400 * x ^ 8 * (1 - x) ^ 4 +
      42796317548903581555200 * x ^ 11 * (1 - x) := by
  rw [L, derivative_mul]
  simp only [P, D, map_sub, derivative_add, derivative_C_mul_X_pow, derivative_C,
    derivative_X, eval_add, eval_sub, eval_one, eval_zero, eval_C, eval_mul, eval_pow, eval_X]
  norm_num
  ring

private theorem cancellation (x : ℝ) :
    (x + 3) * (2 - x) * (derivative Q).eval x = (x + 1 / 2) * P.eval x := by
  simp only [P, Q, map_sub, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub,
    eval_C, eval_mul, eval_pow, eval_X]
  norm_num
  ring

private theorem certificate_zero : L.eval 0 = 0 ∧ P.eval 0 = 0 ∧ Q.eval 0 = 0 := by
  norm_num [L, P, Q, map_sub, derivative_C_mul_X_pow]

private theorem certificate_one : Q.eval 1 < 0.01488717 * D := by
  norm_num [Q, D]

private theorem log_le_L {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    D * log (1 + x) ≤ L.eval x := by
  let f (y : ℝ) := L.eval y - D * log (1 + y)
  have hd (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f ((derivative L).eval y - D * (1 / (1 + y))) y := by
    have hn : 1 + y ≠ 0 := by linarith [hy.1]
    exact (L.hasDerivAt y).sub ((((hasDerivAt_id' y).const_add 1).log hn).const_mul D)
  have hm : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) (HasDerivAt.continuousOn hd)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have h := interior_subset hy
    have h₀ := h.1
    have h₁ := sub_nonneg.mpr h.2
    rw [(hd y h).deriv, sub_nonneg, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),
      mul_comm, ← sub_nonneg, residual]
    positivity
  have h := hm (left_mem_Icc.mpr zero_le_one) hx hx.1
  simpa [f, certificate_zero.1] using h

private theorem integrable_delay :
    IntervalIntegrable (fun t : ℝ ↦ log (t - 1) / t) volume 2 3 := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    (((continuousOn_id.sub continuousOn_const).log ?_).div continuousOn_id ?_)
  · intro t ht
    change t - 1 ≠ 0
    linarith [ht.1]
  · intro t ht
    change t ≠ 0
    linarith [ht.1]

private theorem delay_le_P {u : ℝ} (hu : u ∈ Icc (3 : ℝ) 4) :
    D * delayIntegral u ≤ P.eval (u - 3) := by
  have ha : 2 ≤ u - 1 := by linarith [hu.1]
  have hb : u - 1 ≤ 3 := by linarith [hu.2]
  have hi := integrable_delay.mono_set (show uIcc 2 (u - 1) ⊆ uIcc (2 : ℝ) 3 by
    rw [uIcc_of_le ha, uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    exact Icc_subset_Icc_right hb)
  rw [delayIntegral_def, ← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ t : ℝ in 2..u - 1, (derivative P).eval (t - 2) := by
      apply intervalIntegral.integral_mono_on ha (hi.const_mul D)
        (((derivative P).continuous.comp
          (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      intro t ht
      have ht₀ : 0 < t := by linarith [ht.1]
      have h := log_le_L (x := t - 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [L, eval_mul, eval_add, eval_C, eval_X, show 1 + (t - 2) = t - 1 by ring,
        show 2 + (t - 2) = t by ring, mul_comm t] at h
      rwa [← mul_div_assoc, div_le_iff₀ ht₀]
    _ = P.eval (u - 3) := by
      rw [intervalIntegral.integral_comp_sub_right (f := fun x ↦ (derivative P).eval x),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
          ((derivative P).continuous.intervalIntegrable _ _),
        sub_self, certificate_zero.2.1, sub_zero, show u - 1 - 2 = u - 3 by ring]

private theorem weighted_le_Q {u : ℝ} (hu : u ∈ Icc (3 : ℝ) 4) :
    D * (10 * delayIntegral u / (u * (5 - u)) / 4 - delayIntegral u / u) ≤
      (derivative Q).eval (u - 3) := by
  have hu₀ : 0 < u := by linarith [hu.1]
  have hu₁ : 0 < 5 - u := by linarith [hu.2]
  have h := cancellation (u - 3)
  rw [sub_add_cancel, show 2 - (u - 3) = 5 - u by ring] at h
  apply le_of_mul_le_mul_left _ (show 0 < u * (5 - u) by positivity)
  rw [h]
  calc
    _ = (u - 3 + 1 / 2) * (D * delayIntegral u) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (delay_le_P hu) (by linarith [hu.1])

private theorem weighted_sub_le :
    D * (weightedIntegral / 4 - lowerIntegral) ≤ Q.eval 1 := by
  have hc : ContinuousOn delayIntegral (Icc 3 4) := by
    have h := intervalIntegral.continuousOn_primitive_interval' integrable_delay left_mem_uIcc
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at h
    refine h.comp (continuousOn_id.sub continuousOn_const) ?_
    intro u hu
    change u - 1 ∈ Icc (2 : ℝ) 3
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h₀ : ∀ u ∈ Icc (3 : ℝ) 4, u ≠ 0 := fun u hu ↦ by linarith [hu.1]
  have h₁ : ∀ u ∈ Icc (3 : ℝ) 4, u * (5 - u) ≠ 0 :=
    fun u hu ↦ mul_ne_zero (h₀ u hu) (by linarith [hu.2])
  have hab : (3 : ℝ) ≤ 4 := by norm_num
  have hw : IntervalIntegrable (fun u ↦ 10 * delayIntegral u / (u * (5 - u))) volume 3 4 :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((hc.const_mul 10).div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) h₁)
  have hl : IntervalIntegrable (fun u ↦ delayIntegral u / u) volume 3 4 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hc.div continuousOn_id h₀)
  rw [weightedIntegral_def, lowerIntegral_def, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (hw.div_const 4) hl, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hab (g := fun u ↦ (derivative Q).eval (u - 3))
    (((hw.div_const 4).sub hl).const_mul D)
    (((derivative Q).continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    (fun _ hu ↦ weighted_le_Q hu)).trans_eq ?_
  rw [intervalIntegral.integral_comp_sub_right (f := fun x ↦ (derivative Q).eval x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Q.hasDerivAt x)
      ((derivative Q).continuous.intervalIntegrable _ _),
    sub_self, certificate_zero.2.2, sub_zero, show (4 : ℝ) - 3 = 1 by norm_num]

/-- Direct comparison of the two delay integrals, before the logarithmic estimate. -/
theorem lowerIntegral_sub_weightedIntegral_div_four_gt :
    -0.01488717 < lowerIntegral - weightedIntegral / 4 := by
  have h := weighted_sub_le.trans_lt certificate_one
  rw [mul_comm (0.01488717 : ℝ)] at h
  have hD : 0 < D := by norm_num [D]
  linarith only [lt_of_mul_lt_mul_left h hD.le]

/-- The original-family numerical coefficient with the delay integrals retained.
This estimate precedes the sieve and distribution errors. -/
theorem lower_coefficient_sub_half_weighted_coefficient_gt :
    2.653491 < 8 * (log 4 + lowerIntegral) - 8 * (log 8 + weightedIntegral / 2) / 2 := by
  rw [log_four_eq, show log 8 = 3 * log 2 by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, Nat.cast_ofNat]]
  linarith only [log_two_gt_d9, lowerIntegral_sub_weightedIntegral_div_four_gt]

end TauCeti.SieveWeighted.Chen
