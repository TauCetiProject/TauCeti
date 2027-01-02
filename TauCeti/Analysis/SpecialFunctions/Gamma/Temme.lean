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
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Temme's phase for the reciprocal Gamma function

The steepest descent path through the positive saddle of the Hankel integral has radial
factor `1 / sinc t`. In these coordinates the phase `Real.temmePhi` is analytic even at the
saddle and positive elsewhere in `(-π, π)`. This gives a uniform integrable bound for the
exponential in Temme's integral on the closed right half-plane.

`Complex.tendsto_integral_exp_mul_exp_temmeLogPath_sub_mul_deriv` evaluates the symmetric limit
along the normalized path `exp (Real.temmeLogPath t)` in terms of the angular integral.
The horizontal velocity cancels by parity.
`Complex.analyticOnNhd_integral_exp_neg_mul_temmePhi` gives holomorphy in the open right
half-plane.

See N. M. Temme, *Special Functions*, §3.6.3, (3.34), p. 69 and DLMF 5.9.2_5.
-/

public section

open Set MeasureTheory

namespace Real

/-- Temme's phase `1 - t cot t + log (t / sin t)`, extended by zero at the saddle. -/
noncomputable def temmePhi (t : ℝ) : ℝ := 1 - cos t / sinc t - log (sinc t)

theorem temmePhi_def (t : ℝ) : temmePhi t = 1 - cos t / sinc t - log (sinc t) := (rfl)

@[simp] theorem temmePhi_zero : temmePhi 0 = 0 := by simp [temmePhi_def]

@[simp] theorem temmePhi_neg (t : ℝ) : temmePhi (-t) = temmePhi t := by
  simp [temmePhi_def, sinc_neg]

/-- The cotangent formula away from the removable singularity. -/
theorem temmePhi_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    temmePhi t = 1 - t * cot t + log (t / sin t) := by
  rw [temmePhi_def, sinc_of_ne_zero ht, cot_eq_cos_div_sin, div_div_eq_mul_div,
    ← inv_div (sin t) t, log_inv]
  ring

/-- The phase is analytic across the saddle at zero. -/
theorem analyticOnNhd_temmePhi : AnalyticOnNhd ℝ temmePhi (Ioo (-π) π) := by
  intro t ht
  have hs := analyticAt_sinc t
  have hp := sinc_pos (abs_lt.mpr ht)
  exact (analyticAt_const.sub (analyticAt_cos_div_sinc (abs_lt.mpr ht))).sub (hs.log hp)

/-- The angular part of the phase is nonnegative, leaving the logarithmic radial term. -/
theorem neg_log_sinc_le_temmePhi {t : ℝ} (ht : |t| < π) :
    -log (sinc t) ≤ temmePhi t := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  rw [temmePhi_of_ne_zero h0, sinc_of_ne_zero h0, ← log_inv, inv_div]
  linarith [mul_cot_le_one_sub_sq_div_three ht, sq_nonneg t]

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
    ‖exp (-z * temmePhi t)‖ ≤ 1 :=
  norm_exp_neg_mul_ofReal_le_one hz (Real.temmePhi_nonneg ht)

private theorem aestronglyMeasurable_temmeIntegrand (z : ℂ) :
    AEStronglyMeasurable (fun t => exp (-z * temmePhi t))
      (volume.restrict (Ioo (-π) π)) := by
  have hc := Real.analyticOnNhd_temmePhi.continuousOn
  exact (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hc)).cexp
    |>.aestronglyMeasurable measurableSet_Ioo

/-- Absolute integrability in Temme's integral throughout the closed right half-plane. -/
theorem intervalIntegrable_exp_neg_mul_temmePhi {z : ℂ} (hz : 0 ≤ z.re) :
    IntervalIntegrable (fun t => exp (-z * temmePhi t)) volume (-π) π := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_self Real.pi_pos.le)]
  refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_temmeIntegrand z) ?_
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
    (fun z _ => aestronglyMeasurable_temmeIntegrand z) ?_ ?_
  · intro z hz
    refine ⟨_, hopen.mem_nhds hz, fun _ => 1, integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun _ hy => norm_exp_neg_mul_temmePhi_le_one (le_of_lt hy) (abs_lt.mpr ht)
  · exact Filter.Eventually.of_forall fun _ => by fun_prop

end Complex

namespace Real

open Complex (I)

/-- Logarithmic coordinates on the normalized steepest descent path through `1`.
The actual path in the punctured plane is `Complex.exp (temmeLogPath t)`. -/
noncomputable def temmeLogPath (t : ℝ) : ℂ := -(log (sinc t) : ℂ) + t * I

theorem temmeLogPath_def (t : ℝ) :
    temmeLogPath t = -(log (sinc t) : ℂ) + t * I := (rfl)

@[simp] theorem temmeLogPath_zero : temmeLogPath 0 = 0 := by simp [temmeLogPath_def]

@[simp] theorem temmeLogPath_re (t : ℝ) : (temmeLogPath t).re = -log (sinc t) := by
  simp [temmeLogPath_def]

@[simp] theorem temmeLogPath_im (t : ℝ) : (temmeLogPath t).im = t := by
  simp [temmeLogPath_def]

@[simp] theorem temmeLogPath_neg (t : ℝ) :
    temmeLogPath (-t) = starRingEnd ℂ (temmeLogPath t) := by
  apply Complex.ext <;> simp [sinc_neg]

/-- The logarithmic path is smooth, including at the saddle. -/
theorem contDiffOn_temmeLogPath {n : WithTop ℕ∞} :
    ContDiffOn ℝ n temmeLogPath (Ioo (-π) π) := by
  intro t ht
  have hp := sinc_pos (abs_lt.mpr ht)
  have hl := ((analyticAt_sinc t).log hp).contDiffAt (n := n)
  simp_rw [funext temmeLogPath_def]
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffAt t hl).neg.add
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)).contDiffWithinAt

/-- Cartesian coordinates of the contour, with imaginary coordinate exactly `t`. -/
theorem exp_temmeLogPath {t : ℝ} (ht : |t| < π) :
    Complex.exp (temmeLogPath t) = ↑(cos t / sinc t) + t * I := by
  have hp := sinc_pos ht
  rw [temmeLogPath_def, Complex.exp_add, Complex.exp_neg,
    ← Complex.ofReal_exp, exp_log hp, Complex.exp_ofReal_mul_I, ← mul_sinc t]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

/-- On the descent path the normalized Hankel exponent is real and equals minus
Temme's phase. -/
theorem exp_temmeLogPath_sub_one_sub_temmeLogPath {t : ℝ} (ht : |t| < π) :
    Complex.exp (temmeLogPath t) - 1 - temmeLogPath t = -(temmePhi t : ℂ) := by
  rw [exp_temmeLogPath ht, temmeLogPath_def, temmePhi_def]
  push_cast
  ring

/-- The velocity of the contour splits into an odd horizontal component and constant
vertical component. -/
theorem deriv_exp_temmeLogPath {t : ℝ} (ht : |t| < π) :
    deriv (fun u => Complex.exp (temmeLogPath u)) t =
      ↑(deriv (fun u => cos u / sinc u) t) + I := by
  have he : (fun u => Complex.exp (temmeLogPath u)) =ᶠ[nhds t]
      fun u => ↑(cos u / sinc u) + (u : ℂ) * I := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds ht] with u hu
    exact exp_temmeLogPath hu
  rw [he.deriv_eq]
  have hd := (analyticAt_cos_div_sinc ht).differentiableAt.hasDerivAt
  simpa using (hd.ofReal_comp.fun_add ((hasDerivAt_id' t).ofReal_comp.mul_const I)).deriv

end Real

namespace Complex

open scoped Real
open Real (temmePhi temmeLogPath)

/-- On any symmetric truncation of the descent path, the normalized Hankel integral
reduces by symmetry to `I` times the angular integral. -/
theorem integral_exp_mul_exp_temmeLogPath_sub_mul_deriv (z : ℂ) {r : ℝ} (hr : |r| < π) :
    (∫ t in -r..r, exp (z * (exp (temmeLogPath t) - 1 - temmeLogPath t)) *
      deriv (fun u => exp (temmeLogPath u)) t) =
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
    (Real.analyticAt_cos_div_sinc (ht t h)).deriv.continuousAt.continuousWithinAt
  have hzero : (∫ t in -r..r, f t * ↑(deriv a t)) = 0 := by
    have hd (t : ℝ) : deriv a (-t) = -deriv a t :=
      TauCeti.deriv_neg_eq_neg_of_eventually_even
        (Filter.Eventually.of_forall fun u => by simp [a, Real.sinc_neg])
    apply intervalIntegral.integral_eq_zero_of_odd
    exact Filter.Eventually.of_forall fun t => by simp [f, hd]
  calc
    _ = ∫ t in -r..r, f t * ↑(deriv a t) + f t * I := by
      apply intervalIntegral.integral_congr
      intro t h
      dsimp only
      rw [Real.exp_temmeLogPath_sub_one_sub_temmeLogPath (ht t h), mul_neg, ← neg_mul,
        Real.deriv_exp_temmeLogPath (ht t h), mul_add]
    _ = _ := by
      rw [intervalIntegral.integral_add, hzero, zero_add, intervalIntegral.integral_mul_const]
      · exact (hc.mul (continuous_ofReal.comp_continuousOn ha)).intervalIntegrable
      · exact (hc.mul continuousOn_const).intervalIntegrable

open Filter Topology

/-- The symmetric improper integral along the whole descent path, expressed as an
absolutely convergent angular integral. -/
theorem tendsto_integral_exp_mul_exp_temmeLogPath_sub_mul_deriv {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (fun r : ℝ => ∫ t in -r..r, exp (z * (exp (temmeLogPath t) - 1 - temmeLogPath t)) *
      deriv (fun u => exp (temmeLogPath u)) t) (𝓝[<] π)
      (𝓝 ((∫ t in -π..π, exp (-z * temmePhi t)) * I)) := by
  have hi := intervalIntegrable_exp_neg_mul_temmePhi hz
  have hc := TauCeti.intervalIntegral.continuousOn_integral_prod hi (-π, π)
    ⟨left_mem_uIcc, right_mem_uIcc⟩
  have hmem : ∀ᶠ r in 𝓝[<] π, |r| < π := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self Real.pi_pos)] with r hr using abs_lt.mpr hr
  have hend : Tendsto (fun r : ℝ => (-r, r)) (𝓝[<] π)
      (𝓝[uIcc (-π) π ×ˢ uIcc (-π) π] (-π, π)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.neg.prodMk_nhds tendsto_id), ?_⟩
    filter_upwards [hmem] with r hr
    exact ⟨mem_uIcc.mpr (.inl (abs_le.mp (by simpa only [abs_neg] using hr.le : |-r| ≤ π))),
      mem_uIcc.mpr (.inl (abs_le.mp hr.le))⟩
  refine ((hc.tendsto.comp hend).mul_const I).congr' ?_
  filter_upwards [hmem] with r hr using
    (integral_exp_mul_exp_temmeLogPath_sub_mul_deriv z hr).symm

end Complex
