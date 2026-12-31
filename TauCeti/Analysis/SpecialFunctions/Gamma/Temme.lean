/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Temme's phase for the reciprocal Gamma function

The steepest descent path through the positive saddle of the Hankel integral has radial
factor `1 / sinc t`. In these coordinates the phase `Real.temmePhi` is analytic even at the
saddle and positive elsewhere in `(-π, π)`. This gives a uniform integrable bound for the
exponential in Temme's integral on the closed right half-plane.

`Complex.tendsto_integral_exp_temmePath_mul_deriv` evaluates the symmetric limit along the
normalized path in terms of the angular integral. The horizontal velocity cancels by parity.
`Complex.analyticOnNhd_integral_exp_neg_mul_temmePhi` gives holomorphy in the open right
half-plane.

See N. M. Temme, *Special Functions*, §3.6.3, (3.34), p. 69 and DLMF 5.9.2_5.
-/

public section

open Set MeasureTheory

namespace Real

/-- Temme's phase `1 - t cot t + log (t / sin t)`, extended by zero at the saddle. -/
noncomputable def temmePhi (t : ℝ) : ℝ := 1 - cos t / sinc t - log (sinc t)

theorem temmePhi_eq (t : ℝ) : temmePhi t = 1 - cos t / sinc t - log (sinc t) := (rfl)

@[simp] theorem temmePhi_zero : temmePhi 0 = 0 := by simp [temmePhi_eq]

@[simp] theorem temmePhi_neg (t : ℝ) : temmePhi (-t) = temmePhi t := by
  simp [temmePhi_eq, sinc_neg]

/-- The cotangent formula away from the removable singularity. -/
theorem temmePhi_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    temmePhi t = 1 - t * cot t + log (t / sin t) := by
  rw [temmePhi_eq, sinc_of_ne_zero ht, cot_eq_cos_div_sin, div_div_eq_mul_div,
    ← inv_div (sin t) t, log_inv]
  ring

private theorem analyticAt_temmeAbscissa {t : ℝ} (ht : |t| < π) :
    AnalyticAt ℝ (fun u => Real.cos u / Real.sinc u) t := by
  exact Real.analyticAt_cos.div (Real.analyticAt_sinc t) (Real.sinc_pos ht).ne'

/-- The phase is analytic across the saddle at zero. -/
theorem analyticOnNhd_temmePhi : AnalyticOnNhd ℝ temmePhi (Ioo (-π) π) := by
  intro t ht
  have hs := analyticAt_sinc t
  have hp := sinc_pos (abs_lt.mpr ht)
  exact (analyticAt_const.sub (analyticAt_temmeAbscissa (abs_lt.mpr ht))).sub (hs.log hp)

/-- The angular part of the phase is nonnegative, leaving the logarithmic radial term. -/
theorem neg_log_sinc_le_temmePhi {t : ℝ} (ht : |t| < π) :
    -log (sinc t) ≤ temmePhi t := by
  have hp := sinc_pos ht
  have hc : cos t ≤ sinc t := by
    rcases lt_or_ge |t| (π / 2) with h | h
    · exact cos_le_sinc h
    rw [← cos_abs]
    exact (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])).trans hp.le
  rw [temmePhi_eq]
  linarith [(div_le_one hp).mpr hc]

/-- Zero is the unique minimum of Temme's phase on the open interval. -/
theorem temmePhi_pos {t : ℝ} (ht : |t| < π) (hne : t ≠ 0) : 0 < temmePhi t := by
  have hs := sinc_lt_one hne
  exact (neg_pos.mpr (log_neg (sinc_pos ht) hs)).trans_le (neg_log_sinc_le_temmePhi ht)

/-- Nonnegativity of the phase throughout the interval of integration. -/
theorem temmePhi_nonneg {t : ℝ} (ht : |t| < π) : 0 ≤ temmePhi t :=
  (neg_nonneg.mpr (log_nonpos (sinc_pos ht).le (sinc_le_one t))).trans
    (neg_log_sinc_le_temmePhi ht)

end Real

namespace Complex

open scoped Real
open Real (temmePhi)

/-- The modulus of the exponential in Temme's integral is at most one even on the
imaginary axis. -/
theorem norm_exp_neg_mul_temmePhi_le_one {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : |t| < π) :
    ‖exp (-z * temmePhi t)‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Real.temmePhi_nonneg ht)

private theorem measurable_temmeIntegrand (z : ℂ) :
    AEStronglyMeasurable (fun t => exp (-z * temmePhi t))
      (volume.restrict (Ioo (-π) π)) := by
  have hc := Real.analyticOnNhd_temmePhi.continuousOn
  exact (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hc)).cexp
    |>.aestronglyMeasurable measurableSet_Ioo

/-- Absolute integrability in Temme's integral throughout the closed right half-plane. -/
theorem intervalIntegrable_exp_neg_mul_temmePhi {z : ℂ} (hz : 0 ≤ z.re) :
    IntervalIntegrable (fun t => exp (-z * temmePhi t)) volume (-π) π := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_self Real.pi_pos.le)]
  refine (integrable_const (1 : ℝ)).mono' (measurable_temmeIntegrand z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_exp_neg_mul_temmePhi_le_one hz (abs_lt.mpr ht)

/-- Holomorphy of the angular integral in Temme's representation. This permits analytic
continuation from the positive real axis after deforming the Hankel contour there. -/
theorem analyticOnNhd_integral_exp_neg_mul_temmePhi :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ t in -π..π, exp (-z * temmePhi t)) {z | 0 < z.re} := by
  simp only [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    integral_Ioc_eq_integral_Ioo]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine TauCeti.analyticOnNhd_integral_of_dominated hopen
    (fun z _ => measurable_temmeIntegrand z) ?_ ?_
  · intro z hz
    refine ⟨_, hopen.mem_nhds hz, fun _ => 1, integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun _ hy => norm_exp_neg_mul_temmePhi_le_one (le_of_lt hy) (abs_lt.mpr ht)
  · exact Filter.Eventually.of_forall fun _ => by fun_prop

/-- Logarithmic coordinates on the normalized steepest descent path through `1`.
The actual path in the punctured plane is `exp (temmePath t)`. -/
noncomputable def temmePath (t : ℝ) : ℂ := -(Real.log (Real.sinc t) : ℂ) + t * I

theorem temmePath_eq (t : ℝ) :
    temmePath t = -(Real.log (Real.sinc t) : ℂ) + t * I := (rfl)

@[simp] theorem temmePath_zero : temmePath 0 = 0 := by simp [temmePath_eq]

/-- The logarithmic path is smooth, including at the saddle. -/
theorem contDiffOn_temmePath {n : WithTop ℕ∞} :
    ContDiffOn ℝ n temmePath (Ioo (-π) π) := by
  intro t ht
  have hp := Real.sinc_pos (abs_lt.mpr ht)
  have hl := ((Real.analyticAt_sinc t).log hp).contDiffAt (n := n)
  simp_rw [funext temmePath_eq]
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffAt t hl).neg.add
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)).contDiffWithinAt

/-- Cartesian coordinates of the contour, with imaginary coordinate exactly `t`. -/
theorem exp_temmePath {t : ℝ} (ht : |t| < π) :
    exp (temmePath t) = ↑(Real.cos t / Real.sinc t) + t * I := by
  have hp := Real.sinc_pos ht
  rw [temmePath_eq, exp_add, exp_neg, ← ofReal_exp, Real.exp_log hp, exp_ofReal_mul_I,
    ← Real.mul_sinc t]
  push_cast
  have hn := ofReal_ne_zero.mpr hp.ne'
  field_simp

/-- On the descent path the normalized Hankel exponent is real and equals minus
Temme's phase. -/
theorem exp_temmePath_sub_one_sub_temmePath {t : ℝ} (ht : |t| < π) :
    exp (temmePath t) - 1 - temmePath t = -(temmePhi t : ℂ) := by
  rw [exp_temmePath ht, temmePath_eq, Real.temmePhi_eq]
  push_cast
  ring

/-- The velocity of the contour splits into an odd horizontal component and constant
vertical component. -/
theorem deriv_exp_temmePath {t : ℝ} (ht : |t| < π) :
    deriv (fun u => exp (temmePath u)) t =
      ↑(deriv (fun u => Real.cos u / Real.sinc u) t) + I := by
  have he : (fun u => exp (temmePath u)) =ᶠ[nhds t]
      fun u => ↑(Real.cos u / Real.sinc u) + (u : ℂ) * I := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds ht] with u hu
    exact exp_temmePath hu
  rw [he.deriv_eq]
  have hd := (Real.analyticAt_temmeAbscissa ht).differentiableAt.hasDerivAt
  simpa using (hd.ofReal_comp.fun_add ((hasDerivAt_id' t).ofReal_comp.mul_const I)).deriv

/-- On any symmetric truncation of the descent path, the normalized Hankel integral
reduces by symmetry to `I` times the angular integral. -/
theorem integral_exp_temmePath_mul_deriv (z : ℂ) {r : ℝ} (hr : |r| < π) :
    (∫ t in -r..r, exp (z * (exp (temmePath t) - 1 - temmePath t)) *
      deriv (fun u => exp (temmePath u)) t) =
      (∫ t in -r..r, exp (-z * temmePhi t)) * I := by
  let a := fun u => Real.cos u / Real.sinc u
  let f := fun t => exp (-z * temmePhi t)
  have ht : ∀ t ∈ uIcc (-r) r, |t| < π := by
    intro t h
    rw [mem_uIcc] at h
    rw [abs_lt] at hr ⊢
    rcases h with h | h <;> constructor <;> linarith
  have hc : ContinuousOn f (uIcc (-r) r) := by
    have hp := Real.analyticOnNhd_temmePhi.continuousOn.mono
      (fun t h => abs_lt.mp (ht t h))
    exact (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hp)).cexp
  have ha : ContinuousOn (deriv a) (uIcc (-r) r) := fun t h =>
    (Real.analyticAt_temmeAbscissa (ht t h)).deriv.continuousAt.continuousWithinAt
  have hzero : (∫ t in -r..r, f t * ↑(deriv a t)) = 0 := by
    have he : (fun t => a (-t)) = a := by funext t; simp [a, Real.sinc_neg]
    have hd (t : ℝ) : deriv a (-t) = -deriv a t := by
      have h := deriv_comp_neg a t
      rw [he] at h
      simp [h]
    apply intervalIntegral.integral_eq_zero_of_odd
    exact Filter.Eventually.of_forall fun t => by simp [f, hd]
  calc
    _ = ∫ t in -r..r, f t * ↑(deriv a t) + f t * I := by
      apply intervalIntegral.integral_congr
      intro t h
      dsimp only
      rw [exp_temmePath_sub_one_sub_temmePath (ht t h), mul_neg, ← neg_mul,
        deriv_exp_temmePath (ht t h), mul_add]
    _ = _ := by
      rw [intervalIntegral.integral_add, hzero, zero_add, intervalIntegral.integral_mul_const]
      · exact (hc.mul (continuous_ofReal.comp_continuousOn ha)).intervalIntegrable
      · exact (hc.mul continuousOn_const).intervalIntegrable

open Filter Topology

/-- The symmetric improper integral along the whole descent path, expressed as an
absolutely convergent angular integral. -/
theorem tendsto_integral_exp_temmePath_mul_deriv {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (fun r : ℝ => ∫ t in -r..r, exp (z * (exp (temmePath t) - 1 - temmePath t)) *
      deriv (fun u => exp (temmePath u)) t) (𝓝[<] π)
      (𝓝 ((∫ t in -π..π, exp (-z * temmePhi t)) * I)) := by
  let f := fun t => exp (-z * temmePhi t)
  have he : ∀ᵐ t, f (-t) = f t := Eventually.of_forall fun t => by simp [f]
  have hi := intervalIntegrable_exp_neg_mul_temmePhi hz
  have h0 : (0 : ℝ) ∈ uIcc (-π) π := mem_uIcc.mpr (.inl ⟨neg_nonpos.mpr Real.pi_pos.le,
    Real.pi_pos.le⟩)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi h0 π right_mem_uIcc
  have hmem : ∀ᶠ r in 𝓝[<] π, |r| < π := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self Real.pi_pos)] with r hr using abs_lt.mpr hr
  have hlim : Tendsto (fun r => ∫ t in (0 : ℝ)..r, f t) (𝓝[<] π) (𝓝 (∫ t in (0 : ℝ)..π, f t)) :=
    hc.tendsto.mono_left (nhdsWithin_le_iff.mpr (hmem.mono fun _ hr =>
      mem_uIcc.mpr (.inl (abs_le.mp hr.le))))
  rw [intervalIntegral.integral_eq_two_smul_of_even he]
  refine ((hlim.const_smul (2 : ℝ)).mul_const I).congr' ?_
  filter_upwards [hmem] with r hr
  rw [integral_exp_temmePath_mul_deriv z hr, intervalIntegral.integral_eq_two_smul_of_even he]

end Complex
