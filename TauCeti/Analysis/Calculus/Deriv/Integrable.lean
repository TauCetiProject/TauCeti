/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Integrability of ordinary derivatives

For a `K`-Lipschitz map `f : ℝ → F` vanishing on `[R, ∞)` with `0 ≤ R`, the weighted squared
derivative `r ↦ r ^ k * ‖deriv f r‖ ^ 2` (and `r ↦ r ^ k * (deriv f r) ^ 2` when `F = ℝ`)
is integrable on `(0, ∞)`. An a.e.-strongly measurable function differentiable at a point `x`
satisfies Dini's condition there: its difference quotient at `x` is integrable near `x`.

## Main results

* `LipschitzWith.integrableOn_pow_mul_norm_deriv_sq`: `Ioi 0`-integrability of
  `r ^ k * ‖deriv f r‖ ^ 2` for a Lipschitz map vanishing on `[R, ∞)`.
* `LipschitzWith.integrableOn_pow_mul_deriv_sq`: scalar version for `f : ℝ → ℝ`.
* `DifferentiableAt.exists_intervalIntegrable_inv_smul_sub`: Dini's condition at a point of
  differentiability.
* `ContinuousOn.sq_norm_sub_le_mul_integral_sq_norm_deriv`: squared endpoint displacement is bounded
  by interval length times the integral of the squared speed.
* `ContinuousOn.sq_norm_sub_right_le_mul_integral_sq_norm_deriv`: bound displacement to the right
  endpoint by the energy on a larger subinterval.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open MeasureTheory Set
open scoped NNReal Topology intervalIntegral

namespace TauCeti

/-- For a `K`-Lipschitz map `f : ℝ → F` into a complete space vanishing on `[R, ∞)` with
`0 ≤ R`, the weighted squared derivative `r ↦ r ^ k * ‖deriv f r‖ ^ 2` is integrable on `(0, ∞)`. -/
theorem _root_.LipschitzWith.integrableOn_pow_mul_norm_deriv_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ} {K : ℝ≥0} {f : ℝ → F} (hf : LipschitzWith K f)
    {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ r ≥ R, f r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) volume :=
    (continuous_pow k).aestronglyMeasurable.mul ((aestronglyMeasurable_deriv f volume).norm.pow 2)
  have hIoc : IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioc 0 R) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict (R ^ k * (K : ℝ) ^ 2) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _))]
    have hnorm : ‖deriv f r‖ ≤ K := norm_deriv_le_of_lipschitz hf
    exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _)
      (sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg K.coe_nonneg]))
      (sq_nonneg _) (pow_nonneg hR _)
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioi R) := by
    refine integrableOn_zero.congr_fun (fun r (hr : R < r) ↦ ?_) measurableSet_Ioi
    have h0 : f =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun x hx ↦ hfR x hx.le
    simp [h0.deriv_eq]
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hIoc.union hIoi

/-- For a `K`-Lipschitz real function `f : ℝ → ℝ` vanishing on `[R, ∞)` with `0 ≤ R`, the
weighted squared derivative `r ↦ r ^ k * (deriv f r) ^ 2` is integrable on `(0, ∞)`. -/
theorem _root_.LipschitzWith.integrableOn_pow_mul_deriv_sq {k : ℕ} {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ r ≥ R, f r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (deriv f r) ^ 2) (Ioi 0) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    hf.integrableOn_pow_mul_norm_deriv_sq (k := k) hR hfR

/-- **Dini's condition at a point of differentiability.** If `f : ℝ → E` is a.e. strongly
measurable and differentiable at `x`, then the difference quotient `v ↦ v⁻¹ • (f (x - v) - f x)`
is integrable on `[-δ, δ]` for some `δ > 0`, since it converges as `v → 0`. -/
theorem _root_.DifferentiableAt.exists_intervalIntegrable_inv_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hm : AEStronglyMeasurable f volume) :
    ∃ δ > 0, IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) volume (-δ) δ := by
  -- the difference quotient converges along `𝓝[≠] 0`, hence almost everywhere near `0`
  have hlim : Filter.Tendsto (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) (𝓝 0 ⊓ ae volume)
      (𝓝 (-deriv f x)) := by
    have h : HasDerivAt f (deriv f x) (x - 0) := by simpa using hf.hasDerivAt
    simpa using (h.comp_const_sub x 0).tendsto_slope_zero.mono_left
      (inf_le_inf_left _ (Filter.le_principal_iff.2 (Measure.ae_ne volume 0)))
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) volume :=
    measurable_inv.aestronglyMeasurable.smul ((hm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
      aestronglyMeasurable_const)
  have hid : Filter.Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨δ, hint, hδ⟩ := ((hlim.eventually_intervalIntegrable_ae
    hmeas.stronglyMeasurableAtFilter (volume.finiteAt_nhds 0)
    (by simpa using hid.neg) hid).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, hint⟩

end TauCeti

namespace ContinuousOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-- Squared displacement on an interval is at most its length times the integral of the
squared speed. The curve is continuous up to the endpoints and differentiable inside. -/
theorem sq_norm_sub_le_mul_integral_sq_norm_deriv (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hd : DifferentiableOn ℝ f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume a b) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖deriv f s‖ ^ 2 := by
  have hE := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hi
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖deriv f s‖) (volume.restrict (Ioo a b)) := by
    simpa only [Function.comp_def, Real.sqrt_sq, norm_nonneg] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)⁻¹) volume a b := intervalIntegrable_const
  obtain ⟨hV, hcs⟩ := TauCeti.intervalIntegrable_and_sq_integral_le_weighted
    (w := fun _ ↦ 1) hab hmeas
    (ae_of_all _ fun _ ↦ zero_lt_one) (by simpa only [one_mul] using hi)
    hconst
  have hdist := norm_sub_le_integral_of_norm_deriv_le_of_le hab hf hd
    (ae_of_all _ fun _ _ ↦ le_rfl) hV
  simp only [one_mul, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans (by rwa [mul_comm])

/-- Squared displacement to the right endpoint is bounded by the length and squared-speed
integral of any larger subinterval with that endpoint. -/
theorem sq_norm_sub_right_le_mul_integral_sq_norm_deriv {l s : ℝ} (hf : ContinuousOn f (Icc l b))
    (hls : l ≤ s) (hsb : s ≤ b) (hd : DifferentiableOn ℝ f (Ioo l b))
    (hi : IntervalIntegrable (fun t ↦ ‖deriv f t‖ ^ 2) volume l b) :
    ‖f b - f s‖ ^ 2 ≤ (b - l) * ∫ t in l..b, ‖deriv f t‖ ^ 2 := by
  have his : IntervalIntegrable (fun t ↦ ‖deriv f t‖ ^ 2) volume s b :=
    hi.mono_set (by simpa only [uIcc_of_le hsb, uIcc_of_le (hls.trans hsb)] using
      Icc_subset_Icc_left hls)
  have htail := intervalIntegral.integral_mono_interval hls hsb le_rfl
    (ae_of_all _ fun _ ↦ sq_nonneg _) hi
  exact ((hf.mono (Icc_subset_Icc_left hls)).sq_norm_sub_le_mul_integral_sq_norm_deriv hsb
    (hd.mono (Ioo_subset_Ioo_left hls)) his).trans
    (mul_le_mul (sub_le_sub_left hls b) htail
      (intervalIntegral.integral_nonneg hsb fun _ _ ↦ sq_nonneg _)
      (sub_nonneg.mpr (hls.trans hsb)))

end ContinuousOn
