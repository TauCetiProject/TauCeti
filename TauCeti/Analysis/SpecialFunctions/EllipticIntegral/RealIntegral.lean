/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Normalized
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real Legendre integrability and the series-totalized elliptic endpoints

The accompanying ordinary consumers reuse existing real integrability APIs.
Those statements do not identify the existing series-totalized `K₀(m/16)` and `E₀(m/16)` with
classical analytic continuations. At `m = -16` both native values are zero, whereas both real
Legendre integrals are strictly positive. At `m = 1` the first-kind series partial sums tend to
positive infinity, while `E₀(1/16) = 2/π` agrees with the normalized second-kind real integral.
The first-kind endpoint real integral is not integrable. The native first-kind endpoint value
is zero by series totalization, rather than a finite classical integral value.
No maximal complex domain or principal-branch identification is asserted here.
-/

public section

open Real MeasureTheory Set

namespace TauCeti


/-- The native series totalization is zero beyond the convergence radius. -/
private theorem ordinaryHypergeometric_eq_zero_of_one_lt_norm {a b c z : ℂ}
    (habc : ∀ n : ℕ, (n : ℂ) ≠ -a ∧ (n : ℂ) ≠ -b ∧ (n : ℂ) ≠ -c)
    (hz : 1 < ‖z‖) : ordinaryHypergeometric a b c z = 0 := by
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_eq_zero_of_not_summable
  intro hs
  have hn := hs.norm
  have hrad := (ordinaryHypergeometricSeries ℂ a b c).le_radius_of_summable_norm
    (r := ‖z‖₊) (by simpa [ordinaryHypergeometricSeries,
      FormalMultilinearSeries.ofScalars_norm, norm_smul, norm_pow] using hn)
  rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c habc] at hrad
  have hle : ‖z‖ ≤ 1 := by exact_mod_cast hrad
  exact not_le_of_gt hz hle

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

/-- At the real parameter m = -16, native E₀(m/16) is the zero totalization. -/
theorem ellipticSecondKindE0_neg_one : ellipticSecondKindE0 (-1) = 0 := by
  rw [ellipticSecondKindE0_apply]
  exact ordinaryHypergeometric_eq_zero_of_one_lt_norm elliptic_parameters_nonpole (by norm_num)

/-- At the same parameter native K₀(m/16) is also zero. -/
theorem ellipticFirstKindK0_neg_one : ellipticFirstKindK0 (-1) = 0 := by
  rw [ellipticFirstKindK0_apply]
  apply ordinaryHypergeometric_eq_zero_of_one_lt_norm
  · intro n
    exact ⟨(elliptic_parameters_nonpole n).2.1,
      (elliptic_parameters_nonpole n).2.1, (elliptic_parameters_nonpole n).2.2⟩
  · norm_num



/-- The real Legendre second-kind integral is strictly positive at m = -16. -/
theorem legendre_second_integral_neg_sixteen_pos :
    0 < (2 / π) * ∫ t : ℝ in 0..π / 2, sqrt (1 + 16 * sin t ^ 2) := by
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos (by positivity)
  · exact (by fun_prop : Continuous fun t : ℝ ↦ sqrt (1 + 16 * sin t ^ 2)).continuousOn
  · intro t _ht
    positivity
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by norm_num⟩

/-- The real Legendre first-kind integral is likewise strictly positive. -/
theorem legendre_first_integral_neg_sixteen_pos :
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
  rw [ellipticSecondKindE0_neg_one]
  exact (ne_of_gt legendre_second_integral_neg_sixteen_pos).symm

/-- The same negative-real-parameter counterexample for the first kind. -/
theorem ellipticFirstKindK0_neg_one_ne_legendre_integral :
    (ellipticFirstKindK0 (-1)).re ≠
      (2 / π) * ∫ t : ℝ in 0..π / 2, (sqrt (1 + 16 * sin t ^ 2))⁻¹ := by
  rw [ellipticFirstKindK0_neg_one]
  exact (ne_of_gt legendre_first_integral_neg_sixteen_pos).symm



private theorem k_coefficient_lower_bound (n : ℕ) :
    1 / (4 * (n : ℝ)) ≤ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n := by
  by_cases hn : 1 ≤ n
  · induction n, hn using Nat.le_induction with
    | base => norm_num [ordinaryHypergeometricCoefficient]
    | succ n hn ih =>
      rw [ordinaryHypergeometricCoefficient_add_one]
      have _hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hfac : 0 ≤ ((1 / 2 : ℝ) + n) * (1 / 2 + n) / ((n + 1) * (1 + n)) := by
        positivity
      calc
        1 / (4 * ((n + 1 : ℕ) : ℝ)) ≤
            ((1 / 2 : ℝ) + n) * (1 / 2 + n) / ((n + 1) * (1 + n)) * (1 / (4 * n)) := by
          push_cast
          field_simp
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left ih hfac
  · have hn0 : n = 0 := by omega
    subst n
    norm_num [ordinaryHypergeometricCoefficient]

/-- The first-kind Gauss series diverges at the real endpoint m = 1. -/
theorem not_summable_elliptic_first_coefficients_one :
    ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n) := by
  intro hs
  have hc : Summable (fun n : ℕ ↦ 1 / (4 * ((n + 1 : ℕ) : ℝ))) := by
    apply Summable.of_nonneg_of_le (fun n ↦ by positivity)
      (fun n ↦ k_coefficient_lower_bound (n + 1))
    exact (summable_nat_add_iff 1).2 hs
  have hd := hc.mul_left 4
  have he : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    convert hd using 1
    funext n
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 he)

private theorem ofReal_ordinaryHypergeometricCoefficient (a b c : ℝ) (n : ℕ) :
    ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) =
      ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    simp only [ordinaryHypergeometricCoefficient_add_one]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
    rw [← ih]
    simp only [ordinaryHypergeometricCoefficient, Complex.ofReal_mul, Complex.ofReal_inv]

/-- The actual complex K series has no HasSum at the parameter endpoint m = 1. -/
theorem not_hasSum_ellipticFirstKindK0_endpoint (v : ℂ) :
    ¬ HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n) v := by
  intro hs
  apply not_summable_elliptic_first_coefficients_one
  have hr := (Complex.reCLM.hasSum hs).summable
  convert hr using 1
  funext n
  change ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n =
    (ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n).re
  have hc := congrArg Complex.re (ofReal_ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 n)
  simpa only [Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using hc

/-- Partial sums of the first-kind endpoint series grow without bound. -/
theorem tendsto_elliptic_first_partialSums_one :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n)
      Filter.atTop Filter.atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg ?_).1
    not_summable_elliptic_first_coefficients_one
  intro n
  cases n with
  | zero => norm_num [ordinaryHypergeometricCoefficient]
  | succ n =>
    exact le_trans (by positivity) (k_coefficient_lower_bound (n + 1))



/-- At the endpoint the native second-kind value agrees with the normalized real integral. -/
theorem ellipticSecondKindE0_endpoint_eq_legendre_integral :
    ellipticSecondKindE0 (1 / 16) =
      ((2 / Real.pi) * ∫ t : ℝ in 0..Real.pi / 2,
        Real.sqrt (1 - Real.sin t ^ 2) : ℝ) := by
  have he : (∫ t : ℝ in 0..Real.pi / 2, Real.sqrt (1 - Real.sin t ^ 2)) = 1 := by
    calc
      _ = ∫ t : ℝ in 0..Real.pi / 2, Real.cos t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by positivity)] at ht
        exact (Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos, ht.1]) ht.2).symm
      _ = 1 := by rw [integral_cos]; norm_num
  rw [he, mul_one]
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using ellipticSecondKindE0_one_div_sixteen


/-- The classical first-kind real integral is not integrable at m = 1. -/
theorem not_intervalIntegrable_legendre_first_one :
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
  apply not_hasSum_ellipticFirstKindK0_endpoint _
  simpa [ordinaryHypergeometricCoefficient] using hs.hasSum

end TauCeti
