/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Data.Real.Truncation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic

/-!
# The compensated sine integral

For `c > 0`,

`∫₀^∞ (x 1_{x ≤ c} - sin x) / x ^ 2 dx = γ - 1 + log c`,

where `γ` is Euler's constant. The weight `x ^ (-2)` is the density of the Lévy measure of a stable
law of index one, and `x 1_{|x| ≤ c}` and `sin x` are two ways to compensate small jumps. For
another index the two compensators differ by a power of `c`; at index one they differ by a
logarithm.

The integral is evaluated with the cosine integral `Ci`: the function `Ci(x) - sin x / x` is a
primitive of `sin x / x ^ 2`, vanishes at infinity, and is `log x + γ - 1 + o(1)` as `x → 0⁺`.

## Main results

* `TauCeti.integrableOn_Ioi_truncate_sub_sin_div_sq`: the integrand is integrable on `(0, ∞)`.
* `TauCeti.integral_Ioi_truncate_sub_sin_div_sq`: the value of the integral.

## References

* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/6.2), (6.2.12) and
  (6.2.13), for the cosine integral and its behaviour at `0`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti

/-- `Ci(x) - sin x / x`, a primitive of `sin x / x ^ 2` on `(0, ∞)`. -/
private noncomputable def ciPrimitive (x : ℝ) : ℝ := (cosIntegral x).re - Real.sin x / x

private theorem hasDerivAt_ciPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt ciPrimitive (Real.sin x / x ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (cosIntegral x).re) (Real.cos x / x) x := by
    have := (hasDerivAt_cosIntegral (Complex.ofReal_mem_slitPlane.2 hx)).real_of_complex
    rwa [← Complex.ofReal_cos, ← Complex.ofReal_div, Complex.ofReal_re] at this
  refine (h1.sub ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.ne')).congr_deriv ?_
  simp only [id]
  field_simp
  ring

private theorem tendsto_ciPrimitive_atTop : Tendsto ciPrimitive atTop (𝓝 0) := by
  have h1 := (Complex.continuous_re.tendsto _).comp tendsto_cosIntegral_ofReal_atTop
  have h2 : Tendsto (fun x : ℝ ↦ Real.sin x / x) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall Real.neg_one_le_sin) (.of_forall Real.sin_le_one)
      tendsto_id
  have h := h1.sub h2
  rw [Complex.zero_re, sub_zero] at h
  exact h.congr fun x ↦ by simp [ciPrimitive]

/-- Near `0`, the primitive behaves like `log x + γ - 1`. -/
private theorem tendsto_ciPrimitive_sub_log : Tendsto (fun x ↦ ciPrimitive x - Real.log x) (𝓝[>] 0)
    (𝓝 (Real.eulerMascheroniConstant - 1)) := by
  have h1 : Tendsto (fun x : ℝ ↦ (cosIntegralCin x).re) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ ↦ (cosIntegralCin x).re :=
      Complex.continuous_re.comp (differentiable_cosIntegralCin.continuous.comp (by fun_prop))
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have := (h1.neg.add_const Real.eulerMascheroniConstant).sub h2
  rw [neg_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [ciPrimitive, cosIntegral_def, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    ← Complex.ofReal_log hx.le]
  ring

/-- The function `(x 1_{x ≤ c} - sin x) / x ^ 2` is integrable on `(0, ∞)`, for `c > 0`: it is
bounded near `0`, and at most `1 / x ^ 2` in absolute value for `x > c`. -/
theorem integrableOn_Ioi_truncate_sub_sin_div_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x ↦ (Real.truncate c x - Real.sin x) / x ^ 2) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun x ↦ (Real.truncate c x - Real.sin x) / x ^ 2)
      (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  rw [← Ioc_union_Ioi_eq_Ioi hc.le] at hm ⊢
  refine .union (.of_bound measure_Ioc_lt_top (hm.mono_set subset_union_left) c ?_)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).mono'
      (hm.mono_set subset_union_right) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx2 : 0 < x ^ 2 := pow_pos hx.1 2
    rw [Real.truncate_of_abs_le (by rw [abs_of_pos hx.1]; exact hx.2), Real.norm_eq_abs, abs_div,
      abs_of_pos hx2, div_le_iff₀ hx2]
    refine (Real.abs_sub_sin_le x).trans ?_
    rw [abs_of_pos hx.1]
    nlinarith [hx.2, hx.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hc.trans hx
    rw [Real.truncate_of_lt_abs (hx.trans_le (le_abs_self x)), Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hx0 2), zero_sub, abs_neg, Real.rpow_neg hx0.le, Real.rpow_two,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one x)

/-- **The compensated sine integral.** For every truncation level `c > 0`,
`∫₀^∞ (x 1_{x ≤ c} - sin x) / x ^ 2 dx = γ - 1 + log c`, where `γ` is Euler's constant. -/
theorem integral_Ioi_truncate_sub_sin_div_sq {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi 0, (Real.truncate c x - Real.sin x) / x ^ 2 =
      Real.eulerMascheroniConstant - 1 + Real.log c := by
  have hint := integrableOn_Ioi_truncate_sub_sin_div_sq hc
  rw [← Ioc_union_Ioi_eq_Ioi hc.le] at hint ⊢
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)]
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x ↦ Real.log x - ciPrimitive x)
      ((x - Real.sin x) / x ^ 2) x := by
    refine ((Real.hasDerivAt_log hx.ne').sub (hasDerivAt_ciPrimitive hx)).congr_deriv ?_
    field_simp
  have h1 : ∫ x in Ioc 0 c, (Real.truncate c x - Real.sin x) / x ^ 2 =
      Real.log c - ciPrimitive c + (Real.eulerMascheroniConstant - 1) := by
    have hcongr : EqOn (fun x ↦ (Real.truncate c x - Real.sin x) / x ^ 2)
        (fun x ↦ (x - Real.sin x) / x ^ 2) (Ioc 0 c) := fun x hx ↦ by
      simp only
      rw [Real.truncate_of_abs_le (by rw [abs_of_pos hx.1]; exact hx.2)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hc.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hc
        (fa := -(Real.eulerMascheroniConstant - 1)) (fb := Real.log c - ciPrimitive c)
        (fun x hx ↦ hd hx.1) ?_ ?_ ((hd hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
    · ring
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le]
      exact (hint.mono_set subset_union_left).congr_fun hcongr measurableSet_Ioc
    · simpa using tendsto_ciPrimitive_sub_log.neg
  have h2 : ∫ x in Ioi c, (Real.truncate c x - Real.sin x) / x ^ 2 = ciPrimitive c := by
    have hcongr : EqOn (fun x ↦ (Real.truncate c x - Real.sin x) / x ^ 2)
        (fun x ↦ -(Real.sin x / x ^ 2)) (Ioi c) := fun x hx ↦ by
      simp only
      rw [Real.truncate_of_lt_abs (hx.trans_le (le_abs_self x))]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x ↦ -ciPrimitive x) (m := 0)
        (fun x hx ↦ (hasDerivAt_ciPrimitive (hc.trans_le hx)).neg)
        ((hint.mono_set subset_union_right).congr_fun hcongr measurableSet_Ioi)
        (by simpa using tendsto_ciPrimitive_atTop.neg)]
    ring
  rw [h1, h2]
  ring

end TauCeti
