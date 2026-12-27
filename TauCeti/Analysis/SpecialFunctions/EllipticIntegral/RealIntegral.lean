/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Normalized
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real Legendre integrals and totalized elliptic endpoints

The parameter is `m = 16 x`. The native `K₀(x)` and `E₀(x)` vanish when `‖16 x‖ > 1`.
At `m = -16` they differ from the positive real Legendre integrals. At `m = 1`, the
first-kind integrand is not interval-integrable and its Gauss partial sums tend to infinity,
whereas `E₀(1/16) = 2/π` agrees with the normalized Legendre value `E(1)`.

## Main results

* `ellipticFirstKindK0Integral_one`: the segment integral remains `1/(4π)` at `x = 1`.
* `ellipticSecondKindE0_one_div_sixteen_eq_legendreEc`: the second-kind endpoint value.
* `not_intervalIntegrable_inv_sqrt_one_sub_sin_sq`: first-kind endpoint nonintegrability.

These results concern the native series totalization; no global principal-branch
identification is asserted.
-/

public section
open Real MeasureTheory Set

namespace TauCeti

private theorem elliptic_parameters_nonpole (n : ℕ) :
    (n : ℂ) ≠ -(-1 / 2 : ℂ) ∧ (n : ℂ) ≠ -(1 / 2 : ℂ) ∧ (n : ℂ) ≠ -(1 : ℂ) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    have ht : (2 : ℝ) * n = 1 := by linarith
    have hn : 2 * n = 1 := by exact_mod_cast ht
    omega
  constructor
  all_goals
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    have _hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- The native first-kind totalization vanishes strictly outside its series disc. -/
theorem ellipticFirstKindK0_eq_zero_of_one_lt_norm {x : ℂ} (hx : 1 < ‖16 * x‖) :
    ellipticFirstKindK0 x = 0 := by
  rw [ellipticFirstKindK0_apply]
  exact ordinaryHypergeometric_eq_zero_of_one_lt_norm
    (fun n ↦ ⟨(elliptic_parameters_nonpole n).2.1,
      (elliptic_parameters_nonpole n).2.1, (elliptic_parameters_nonpole n).2.2⟩) hx
/-- The native second-kind totalization likewise vanishes outside its series disc. -/
theorem ellipticSecondKindE0_eq_zero_of_one_lt_norm {x : ℂ} (hx : 1 < ‖16 * x‖) :
    ellipticSecondKindE0 x = 0 := by
  rw [ellipticSecondKindE0_apply]
  exact ordinaryHypergeometric_eq_zero_of_one_lt_norm elliptic_parameters_nonpole hx

private theorem integral_first_kind_boundary :
    (∫ t : ℝ in 0..(1 / 16), ellipticFirstKindK0 (t : ℂ)) = (1 / (4 * π) : ℂ) := by
  have hc : (1 / 16 : ℝ) ≠ 0 := by norm_num
  have hs := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ ↦ ellipticFirstKindK0 (t : ℂ)) (a := 0) (b := 1) hc
  have heq : (∫ t : ℝ in 0..(1 / 16), ellipticFirstKindK0 (t : ℂ)) =
      ellipticFirstKindK0Integral (1 / 16) := by
    rw [ellipticFirstKindK0Integral_def, intervalIntegral.integral_const_mul]
    norm_num at hs
    rw [hs]
    ring
  rw [heq, ellipticFirstKindK0Integral_one_div_sixteen]
/-- The native kernel is zero after the positive series endpoint. -/
private theorem first_kind_zero_after_boundary {t : ℝ} (ht : t ∈ uIoc (1 / 16 : ℝ) 1) :
    ellipticFirstKindK0 (t : ℂ) = 0 := by
  rw [uIoc_of_le (by norm_num : (1 / 16 : ℝ) ≤ 1)] at ht
  have ht' : 1 / 16 < t := ht.1
  apply ellipticFirstKindK0_eq_zero_of_one_lt_norm
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith

/-- At x = 1 the totalized native kernel still has a nonzero segment integral. -/
theorem ellipticFirstKindK0Integral_one :
    ellipticFirstKindK0Integral 1 = (1 / (4 * π) : ℂ) := by
  have hn : (1 / (4 * π) : ℂ) ≠ 0 := by positivity
  have hi : IntervalIntegrable (fun t : ℝ ↦ ellipticFirstKindK0 (t : ℂ)) volume 0 (1 / 16) := by
    by_contra h
    exact hn (integral_first_kind_boundary.symm.trans (intervalIntegral.integral_undef h))
  have hz : (fun t : ℝ ↦ ellipticFirstKindK0 (t : ℂ)) =ᵐ[volume.restrict (uIoc (1 / 16) 1)]
      (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact first_kind_zero_after_boundary ht
  have hi' : IntervalIntegrable (fun t : ℝ ↦ ellipticFirstKindK0 (t : ℂ)) volume (1 / 16) 1 :=
    intervalIntegrable_const.congr_ae hz.symm
  have hz' := intervalIntegral.integral_congr_ae_restrict hz
  rw [ellipticFirstKindK0Integral_def]
  simp only [mul_one, one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi', hz',
    intervalIntegral.integral_zero, add_zero, integral_first_kind_boundary]
/-- The second-kind segment identity cannot be extended to all native arguments:
x = 1 is a genuine counterexample, despite the kernel being integrable. -/
theorem ellipticSecondKindE0_one_ne_one_sub_mul_add_integral :
    ellipticSecondKindE0 1 ≠
      (1 - 16 * 1) * ellipticFirstKindK0 1 + 8 * ellipticFirstKindK0Integral 1 := by
  rw [ellipticSecondKindE0_eq_zero_of_one_lt_norm (by norm_num),
    ellipticFirstKindK0_eq_zero_of_one_lt_norm (by norm_num), ellipticFirstKindK0Integral_one]
  norm_num



/-- The real Legendre second-kind integral is strictly positive at m = -16. -/
private theorem two_div_pi_mul_integral_sqrt_one_add_sixteen_mul_sin_sq_pos :
    0 < (2 / π) * ∫ t : ℝ in 0..π / 2, sqrt (1 + 16 * sin t ^ 2) := by
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos (by positivity)
  · exact (by fun_prop : Continuous fun t : ℝ ↦ sqrt (1 + 16 * sin t ^ 2)).continuousOn
  · intro t _ht
    positivity
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by norm_num⟩
/-- The real Legendre first-kind integral is likewise strictly positive. -/
private theorem two_div_pi_mul_integral_inv_sqrt_one_add_sixteen_mul_sin_sq_pos :
    0 < (2 / π) * ∫ t : ℝ in 0..π / 2, (sqrt (1 + 16 * sin t ^ 2))⁻¹ := by
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos (by positivity)
  · apply Continuous.continuousOn
    apply Continuous.inv₀ (by fun_prop)
    intro t
    exact ne_of_gt (sqrt_pos.2 (by positivity))
  · intro t _ht
    positivity
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by norm_num⟩

/-- A genuine negative-real-parameter counterexample to a global integral representation
of the current series-totalized second-kind function. -/
theorem ellipticSecondKindE0_neg_one_ne_legendre_integral :
    (ellipticSecondKindE0 (-1)).re ≠
      (2 / π) * ∫ t : ℝ in 0..π / 2, sqrt (1 + 16 * sin t ^ 2) := by
  rw [ellipticSecondKindE0_eq_zero_of_one_lt_norm (by norm_num)]
  exact (ne_of_gt two_div_pi_mul_integral_sqrt_one_add_sixteen_mul_sin_sq_pos).symm
/-- The same negative-real-parameter counterexample for the first kind. -/
theorem ellipticFirstKindK0_neg_one_ne_legendre_integral :
    (ellipticFirstKindK0 (-1)).re ≠
      (2 / π) * ∫ t : ℝ in 0..π / 2, (sqrt (1 + 16 * sin t ^ 2))⁻¹ := by
  rw [ellipticFirstKindK0_eq_zero_of_one_lt_norm (by norm_num)]
  exact (ne_of_gt two_div_pi_mul_integral_inv_sqrt_one_add_sixteen_mul_sin_sq_pos).symm



/-- The real endpoint coefficient is a square. -/
private theorem ordinaryHypergeometricCoefficient_half_half_one_nonneg (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n := by
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  convert sq_nonneg ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2)) using 1; ring

/-- The real Gauss coefficients at `(1/2, 1/2; 1)` are not summable. -/
theorem not_summable_ordinaryHypergeometricCoefficient_half_half_one :
    ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n) := by
  intro hs
  have hc : Summable (fun n : ℕ ↦
      ‖ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n‖) := by
    convert hs using 1
    funext n
    have heq := ofReal_ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 n
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] at heq
    rw [← heq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact ordinaryHypergeometricCoefficient_half_half_one_nonneg n
  apply Complex.not_summable_norm_gaussTerm_of_re_nonpos
    (a := 1 / 2) (b := 1 / 2) (c := 1) (z := 1)
    (fun n h ↦ (elliptic_parameters_nonpole n).2.1
      (by simpa only [neg_neg] using (congrArg Neg.neg h).symm))
    (fun n h ↦ (elliptic_parameters_nonpole n).2.1
      (by simpa only [neg_neg] using (congrArg Neg.neg h).symm))
    (fun n h ↦ (elliptic_parameters_nonpole n).2.2
      (by simpa only [neg_neg] using (congrArg Neg.neg h).symm)) (by norm_num) (by norm_num)
  simpa only [ofReal_ordinaryHypergeometricCoefficient, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, one_pow, mul_one,
    ordinaryHypergeometricCoefficient_eq_div] using hc
/-- The actual complex K series has no HasSum at the parameter endpoint m = 1. -/
theorem not_hasSum_ordinaryHypergeometricCoefficient_half_half_one (v : ℂ) :
    ¬ HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n) v := by
  intro hs
  apply not_summable_ordinaryHypergeometricCoefficient_half_half_one
  have hr := (Complex.reCLM.hasSum hs).summable
  convert hr using 1
  funext n
  simp only [Complex.reCLM_apply]
  have hc := congrArg Complex.re (ofReal_ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 n)
  simpa only [Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using hc

/-- Partial sums of the first-kind endpoint series grow without bound. -/
theorem tendsto_sum_ordinaryHypergeometricCoefficient_half_half_one_atTop :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n)
      Filter.atTop Filter.atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg ?_).1
    not_summable_ordinaryHypergeometricCoefficient_half_half_one
  intro n
  exact ordinaryHypergeometricCoefficient_half_half_one_nonneg n

/-- At `x = 1/16`, the native second-kind value is the normalized Legendre value `E(1)`. -/
theorem ellipticSecondKindE0_one_div_sixteen_eq_legendreEc :
    ellipticSecondKindE0 (1 / 16) =
      ((2 / Real.pi) * TauCeti.Real.legendreEc 1 : ℝ) := by
  rw [TauCeti.Real.legendreEc_one, mul_one]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
    ellipticSecondKindE0_one_div_sixteen
/-- The first-kind Legendre integrand `(1 - sin² t)^(-1/2)` at `m = 1` is not
interval-integrable on `[0, π/2]`. -/
theorem not_intervalIntegrable_inv_sqrt_one_sub_sin_sq :
    ¬ IntervalIntegrable (fun t : ℝ ↦ (sqrt (1 - sin t ^ 2))⁻¹) volume 0 (π / 2) := by
  intro h
  have hb : (0 : ℝ) ≤ π / 2 := by positivity
  have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).1 h
  have hi : IntegrableOn (fun t : ℝ ↦ (π / 2 - t)⁻¹) (Ioo 0 (π / 2)) := by
    apply hg.mono' (by fun_prop : Measurable fun t : ℝ ↦ (π / 2 - t)⁻¹).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], ht.2⟩
    have hs : cos t ≤ π / 2 - t := by
      simpa only [sin_pi_div_two_sub] using sin_le (by linarith [ht.2] : 0 ≤ π / 2 - t)
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [ht.2] : 0 < π / 2 - t),
      ← cos_eq_sqrt_one_sub_sin_sq (by linarith [pi_pos, ht.1]) ht.2.le]
    exact inv_anti₀ hc hs
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2 hi
  have hk := hj.comp_sub_left (π / 2)
  have hl : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (π / 2) 0 := by
    simpa only [sub_zero, sub_self, sub_sub_cancel] using hk
  have hm := hl.symm
  simp [intervalIntegrable_inv_iff] at hm
  linarith [pi_pos]

/-- At the divergent first-kind endpoint the native totalized series value is zero. -/
theorem ellipticFirstKindK0_one_div_sixteen : ellipticFirstKindK0 (1 / 16) = 0 := by
  rw [ellipticFirstKindK0_apply]
  norm_num
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_eq_zero_of_not_summable
  intro hs
  apply not_hasSum_ordinaryHypergeometricCoefficient_half_half_one _
  simpa [ordinaryHypergeometricCoefficient] using hs.hasSum
end TauCeti
