/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Derivatives and segment integrals of the Gamma function

For `Re z > 0`, Euler's integral `Γ(z) = ∫₀^∞ e^{-t} t^{z-1} dt` may be differentiated under the
integral sign any number of times, and integrated in `z` along a segment of the right half-plane:

`Γ⁽ⁿ⁾(z) = ∫₀^∞ (log t)ⁿ e^{-t} t^{z-1} dt`,
`∫_c^z Γ(w) dw = ∫₀^∞ (t^{z-1} - t^{c-1}) / log t · e^{-t} dt`.

The logarithmic moments are Mellin transforms of `(log t)ⁿ e^{-t}`, so the derivatives follow by
induction from Mathlib's derivative of a Mellin transform, `mellin_hasDerivAt_of_isBigO_rpow`. The
second formula is Fubini's theorem on the product of the segment and the half-line, together with
the elementary integral of `w ↦ t^{w-1}`. The integrand on its right side has a removable
singularity at `t = 1`, where Lean's convention gives it the value `0`; this does not affect the
integral.

## Main results

* `Complex.integrableOn_log_pow_mul_exp_neg_mul_cpow`: convergence of the logarithmic moments.
* `Complex.hasDerivAt_integral_log_pow_mul_exp_neg_mul_cpow`: the derivative in `z` of the `n`-th
  logarithmic moment is the `(n + 1)`-st.
* `Complex.iteratedDeriv_Gamma_eq_integral`: the iterated derivatives of `Γ`.
* `Complex.integral_segment_cpow_sub_one`: the integral of `w ↦ t^{w-1}` along a segment.
* `Complex.integral_segment_Gamma`: the integral of `Γ` along a segment.

## References

* NIST *Digital Library of Mathematical Functions*, (5.9.19) and (5.9.20),
  <https://dlmf.nist.gov/5.9>.
* The route to the first formula is that of B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/Gamma/IntegralRepresentations/FrullaniAndMoments.lean`, which treats real arguments.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Complex

/-- On `(0, ∞)` the integrand of the `n`-th logarithmic moment, in the form used for a Gamma
integral with a complex rate, here equal to `1`. -/
private theorem log_pow_mul_exp_neg_mul_cpow_eq (n : ℕ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (Real.log t : ℂ) ^ n * Real.exp (-t) * (t : ℂ) ^ (z - 1) =
      (t : ℂ) ^ (z - 1) * log t ^ n * exp (-((1 : ℂ) * t)) := by
  rw [ofReal_log ht, ofReal_exp, ofReal_neg, one_mul]
  ring

/-- For `Re z > 0` the logarithmic moment `∫₀^∞ (log t)ⁿ e^{-t} t^{z-1} dt` converges
absolutely. -/
theorem integrableOn_log_pow_mul_exp_neg_mul_cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (Real.log t : ℂ) ^ n * Real.exp (-t) * (t : ℂ) ^ (z - 1))
      (Ioi 0) :=
  (integrableOn_cpow_mul_log_pow_mul_exp_neg_mul_Ioi (s := z - 1) (w := 1)
    (by rw [sub_re, one_re]; linarith) (by simp) n).congr_fun
      (fun _ ht => (log_pow_mul_exp_neg_mul_cpow_eq n z (le_of_lt ht)).symm) measurableSet_Ioi

/-- For `Re z > 0` the derivative in `z` of the logarithmic moment
`∫₀^∞ (log t)ⁿ e^{-t} t^{z-1} dt` is `∫₀^∞ (log t)ⁿ⁺¹ e^{-t} t^{z-1} dt`. -/
theorem hasDerivAt_integral_log_pow_mul_exp_neg_mul_cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt
      (fun z : ℂ => ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) ^ n * Real.exp (-t) * (t : ℂ) ^ (z - 1))
      (∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) ^ (n + 1) * Real.exp (-t) * (t : ℂ) ^ (z - 1)) z := by
  have hbot : (fun t : ℝ => (Real.log t : ℂ) ^ n * exp (-(1 * t))) =O[𝓝[>] 0]
      (· ^ (-(z.re / 2))) := by
    refine .trans (.of_bound 1 ?_) (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
      (neg_neg_of_pos (half_pos hz))).isBigO
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [norm_mul, norm_pow, norm_real, norm_exp, Real.rpow_natCast, Real.norm_eq_abs,
      abs_abs, one_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simpa using ht.le))
  have h := (mellin_hasDerivAt_of_isBigO_rpow (s := z)
    (ContinuousOn.locallyIntegrableOn (by fun_prop (disch := exact fun t ht => ne_of_gt ht))
      measurableSet_Ioi)
    (TauCeti.log_pow_mul_cexp_neg_mul_isLittleO_rpow_atTop n (z := 1) (by simp)
      (-(z.re + 1))).isBigO (lt_add_one _) hbot (half_lt_self hz)).2
  simp only [mellin, smul_eq_mul, real_smul] at h
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun w => ?_) <;>
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_ <;>
    push_cast <;> ring_nf

/-- **Iterated derivatives of the Gamma function** (DLMF 5.9.19): for `Re z > 0` and every `n`,
`Γ⁽ⁿ⁾(z) = ∫₀^∞ (log t)ⁿ e^{-t} t^{z-1} dt`, and the integral converges absolutely. At `n = 0`
this is Euler's integral. -/
theorem iteratedDeriv_Gamma_eq_integral (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (Real.log t : ℂ) ^ n * Real.exp (-t) * (t : ℂ) ^ (z - 1)) (Ioi 0) ∧
    iteratedDeriv n Gamma z =
      ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) ^ n * Real.exp (-t) * (t : ℂ) ^ (z - 1) := by
  refine ⟨integrableOn_log_pow_mul_exp_neg_mul_cpow n hz, ?_⟩
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hΓ : Gamma =ᶠ[𝓝 z] fun w => ∫ t in Ioi (0 : ℝ),
      (Real.log t : ℂ) ^ 0 * Real.exp (-t) * (t : ℂ) ^ (w - 1) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp only [pow_zero, one_mul, Gamma_eq_integral hw, GammaIntegral]
  rw [hΓ.iteratedDeriv_eq]
  exact TauCeti.iteratedDeriv_eqOn_of_derivative_tower
    (F := fun k w => ∫ t in Ioi (0 : ℝ),
      (Real.log t : ℂ) ^ k * Real.exp (-t) * (t : ℂ) ^ (w - 1)) hU
    (fun k _ _ hw => hasDerivAt_integral_log_pow_mul_exp_neg_mul_cpow k hw) hz

/-- For `t ≥ 0`, `t ≠ 1`, the integral of `w ↦ t^{w-1}` along the segment from `c` to `z` is
`(t^{z-1} - t^{c-1}) / log t`. At `t = 0` both sides are `0` by convention. -/
theorem integral_segment_cpow_sub_one (c z : ℂ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≠ 1) :
    ∫ s in (0 : ℝ)..1, (t : ℂ) ^ (c + s * (z - c) - 1) * (z - c) =
      ((t : ℂ) ^ (z - 1) - (t : ℂ) ^ (c - 1)) / Real.log t := by
  rcases ht.eq_or_lt with rfl | ht
  · -- both sides vanish: `0 ^ w = 0` for `w ≠ 0`, and `log 0 = 0`
    rw [Real.log_zero, ofReal_zero, div_zero]
    rcases eq_or_ne z c with rfl | hzc
    · simp
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    have hsub : {s : ℝ | c + s * (z - c) - 1 = 0}.Subsingleton := fun s hs r hr => by
      rw [mem_ofPred_eq] at hs hr
      have h : ((s : ℂ) - r) * (z - c) = 0 := by linear_combination hs - hr
      simpa [sub_eq_zero, hzc] using h
    filter_upwards [hsub.countable.ae_notMem volume] with s hs _
    rw [zero_cpow hs, zero_mul]
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hlog : (Real.log t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one ht ht1)
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => (t : ℂ) ^ (c + s * (z - c) - 1) / Real.log t)
      ((t : ℂ) ^ (c + s * (z - c) - 1) * (z - c)) s := by
    have h := ((((((hasDerivAt_id (s : ℂ)).mul_const (z - c)).const_add c).sub_const 1).const_cpow
      (c := (t : ℂ)) (Or.inl ht0)).div_const (Real.log t : ℂ)).comp_ofReal
    refine h.congr_deriv ?_
    rw [← ofReal_log ht.le, id]
    field_simp
  have hc : Continuous fun s : ℝ => (t : ℂ) ^ (c + s * (z - c) - 1) * (z - c) :=
    ((by fun_prop : Continuous fun s : ℝ => c + s * (z - c) - 1).const_cpow (Or.inl ht0)).mul
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 1), ← sub_div]
  simp

/-- The integrand of the double integral of `(w, t) ↦ t^{w-1} e^{-t}` over a segment of the right
half-plane and `(0, ∞)` is integrable on the product. -/
private theorem integrable_segment_cpow_mul_exp_neg {c z : ℂ} (hc : 0 < c.re) (hz : 0 < z.re) :
    Integrable (Function.uncurry fun s t : ℝ =>
        (t : ℂ) ^ (c + s * (z - c) - 1) * (z - c) * Real.exp (-t))
      ((volume.restrict (Ι (0 : ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
  have hconv {w : ℂ} (hw : 0 < w.re) :
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (w.re - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hw
  have : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]; infer_instance
  have hbound : Integrable (fun p : ℝ × ℝ => (‖z - c‖ : ℝ) *
      (Real.exp (-p.2) * p.2 ^ (c.re - 1) + Real.exp (-p.2) * p.2 ^ (z.re - 1)))
      ((volume.restrict (Ι (0 : ℝ) 1)).prod (volume.restrict (Ioi 0))) :=
    (integrable_const ‖z - c‖).mul_prod ((hconv hc).add (hconv hz))
  refine hbound.mono' (Measurable.aestronglyMeasurable (by
    simp only [Function.uncurry_def]; fun_prop)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioi)]
    with ⟨s, t⟩ ⟨hs, ht⟩
  rw [uIoc_of_le zero_le_one] at hs
  replace ht : 0 < t := ht
  -- the real part of `c + s (z - c)` lies between those of `c` and `z`
  have hre : (c + s * (z - c) - 1).re = c.re - 1 + s * (z.re - c.re) := by
    simp [mul_re]; ring
  have hpow : t ^ (c + s * (z - c) - 1).re ≤ t ^ (c.re - 1) + t ^ (z.re - 1) := by
    rw [hre]
    rcases le_total c.re z.re with h | h
    · exact Real.rpow_le_rpow_add_rpow_of_mem_Icc ht ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · rw [add_comm (t ^ (c.re - 1))]
      exact Real.rpow_le_rpow_add_rpow_of_mem_Icc ht ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  simp only [Function.uncurry_apply_pair]
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_real,
    Real.norm_of_nonneg (Real.exp_pos (-t)).le]
  calc t ^ (c + s * (z - c) - 1).re * ‖z - c‖ * Real.exp (-t)
      = ‖z - c‖ * (Real.exp (-t) * t ^ (c + s * (z - c) - 1).re) := by ring
    _ ≤ _ := by
      rw [← mul_add]
      gcongr

/-- **The integral of the Gamma function along a segment** (DLMF 5.9.20): for `c` and `z` in the
right half-plane, `∫_c^z Γ(w) dw = ∫₀^∞ (t^{z-1} - t^{c-1}) / log t · e^{-t} dt`, where the path on
the left is the segment `w = c + s (z - c)`, `0 ≤ s ≤ 1`, and the integral on the right converges
absolutely. -/
theorem integral_segment_Gamma {c z : ℂ} (hc : 0 < c.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (z - 1) - (t : ℂ) ^ (c - 1)) / Real.log t * Real.exp (-t))
        (Ioi 0) ∧
    ∫ s in (0 : ℝ)..1, Gamma (c + s * (z - c)) * (z - c) =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (z - 1) - (t : ℂ) ^ (c - 1)) / Real.log t * Real.exp (-t) := by
  have hint := integrable_segment_cpow_mul_exp_neg hc hz
  have hinner : (fun t : ℝ => ∫ s in (0 : ℝ)..1,
        (t : ℂ) ^ (c + s * (z - c) - 1) * (z - c) * Real.exp (-t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t => ((t : ℂ) ^ (z - 1) - (t : ℂ) ^ (c - 1)) / Real.log t * Real.exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t ht ht1
    rw [intervalIntegral.integral_mul_const, integral_segment_cpow_sub_one c z (le_of_lt ht) ht1]
  refine ⟨Integrable.congr ?_ hinner, ?_⟩
  · simpa only [intervalIntegral.integral_of_le zero_le_one, uIoc_of_le zero_le_one,
      Function.uncurry_apply_pair] using hint.integral_prod_right
  rw [← integral_congr_ae hinner, ← intervalIntegral_integral_swap hint]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hre : 0 < (c + s * (z - c)).re := by
    have h : (c + s * (z - c)).re = (1 - s) * c.re + s * z.re := by simp [mul_re]; ring
    rw [h]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hc
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hc.le) (mul_pos hs0 hz)
  simp only [Gamma_eq_integral hre, GammaIntegral]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

end Complex
