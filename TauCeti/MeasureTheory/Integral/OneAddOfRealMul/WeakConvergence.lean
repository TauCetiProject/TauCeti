/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Weak continuity of the integrals of `(1 + t s)⁻¹`

Let `Im z > 0`. For `t ≥ 0` the kernel `(1 + t s)⁻¹` is bounded by `|z| / Im z` on the closed region
`0 ≤ Im (z s)`, which contains the real `s ≥ 0`. This file proves that its integral against a
probability measure `ν` on `[0, ∞)` is jointly continuous in `s` and `ν`, for `s` in this region and
for weak convergence of `ν`. No moment of `ν` is needed. The kernel is Lipschitz in `s` with a
constant proportional to `t`, which is not bounded; it is combined with the uniform bound through
the test functions `min 1 (δ t)`, whose integrals are small, uniformly along the filter, for
small `δ`.

These integrals appear in Silverstein's equation for the companion transform of a limiting
population covariance spectrum.

## Main results

* `TauCeti.tendsto_integral_inv_one_add_ofReal_mul_const`: continuity in the measure.
* `TauCeti.tendsto_integral_inv_one_add_ofReal_mul`: joint continuity in the measure and in `s`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {z s : ℂ}

/-- For `0 ≤ Im (z s)` with `Im z > 0`, the integral of `(1 + t s)⁻¹` is weakly continuous on the
probability measures supported on `[0, ∞)`. -/
theorem tendsto_integral_inv_one_add_ofReal_mul_const {νs : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs l (𝓝 ν)) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) :
    Tendsto (fun i ↦ ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hν₀ : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t :=
    ProbabilityMeasure.measure_compl_eq_zero_of_tendsto (K := Ici 0) isClosed_Ici hνs₀ hν
  -- The kernel agrees on `[0, ∞)` with a bounded continuous function on `ℝ`.
  let f : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ (1 + ((max t 0 : ℝ) : ℂ) * s)⁻¹)
    (Continuous.inv₀ (by fun_prop) fun t ↦
      one_add_ofReal_mul_ne_zero hz hs (le_max_right t 0)) (‖z‖ / z.im)
    fun t ↦ norm_inv_one_add_ofReal_mul_le hz hs (le_max_right t 0)
  have hf {ρ : ProbabilityMeasure ℝ} (hρ : ∀ᵐ t ∂(ρ : Measure ℝ), 0 ≤ t) :
      ∫ t, f t ∂(ρ : Measure ℝ) = ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ρ : Measure ℝ) :=
    integral_congr_ae (hρ.mono fun t ht ↦ by simp [f, max_eq_left ht])
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hν f
  rw [hf hν₀] at h
  exact h.congr' (hνs₀.mono fun i hi ↦ hf hi)

/-- The function `min 1 (δ t⁺)` as a bounded continuous function. -/
private def cutoff (δ : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ min 1 (δ * max t 0)) (by fun_prop) 1
    fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _

private lemma cutoff_apply (δ : ℝ≥0) (t : ℝ) : cutoff δ t = min 1 (δ * max t 0) := (rfl)

/-- The integral of `min 1 (δ t⁺)` against a probability measure tends to zero as `δ → 0`. -/
private lemma tendsto_integral_cutoff (ν : ProbabilityMeasure ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ t, cutoff (k + 1 : ℝ≥0)⁻¹ t ∂(ν : Measure ℝ)) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := (ν : Measure ℝ))]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun k ↦ (cutoff _).continuous.aestronglyMeasurable) (integrable_const _)
    (fun k ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
  · rw [cutoff_apply, Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _
  · simp only [cutoff_apply]
    have h : Tendsto (fun k : ℕ ↦ min 1 (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0) * max t 0)) atTop
        (𝓝 (min 1 (0 * max t 0))) := by
      refine tendsto_const_nhds.min (Tendsto.mul_const _ ?_)
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h

/-- **Joint continuity of the kernel integral.** Let `Im z > 0`. If `νᵢ → ν` weakly, all measures
being supported on `[0, ∞)`, and `sᵢ → s` within the region `0 ≤ Im (z s)`, then
`∫ (1 + t sᵢ)⁻¹ dνᵢ → ∫ (1 + t s)⁻¹ dν`. -/
theorem tendsto_integral_inv_one_add_ofReal_mul {νs : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {ss : ι → ℂ} (hν : Tendsto νs l (𝓝 ν)) (hs : Tendsto ss l (𝓝 s))
    (hz : 0 < z.im) (hss₀ : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) :
    Tendsto (fun i ↦ ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hs₀ : 0 ≤ (z * s).im :=
    ge_of_tendsto (((continuous_im.comp (continuous_const_mul z)).tendsto s).comp hs) hss₀
  set c := ‖z‖ / z.im
  have hc : 0 ≤ c := by positivity
  have hint {w : ℂ} (hw : 0 ≤ (z * w).im) {ρ : ProbabilityMeasure ℝ}
      (hρ : ∀ᵐ t ∂(ρ : Measure ℝ), 0 ≤ t) :
      Integrable (fun t : ℝ ↦ (1 + (t : ℂ) * w)⁻¹) (ρ : Measure ℝ) :=
    .of_bound (by fun_prop : Measurable fun t : ℝ ↦ (1 + (t : ℂ) * w)⁻¹).aestronglyMeasurable c
      (hρ.mono fun t ht ↦ norm_inv_one_add_ofReal_mul_le hz hw ht)
  -- It suffices to change `sᵢ` into `s` in the integral against `νᵢ`.
  refine (tendsto_integral_inv_one_add_ofReal_mul_const hν hz hs₀ hνs₀).congr_dist ?_
  -- The difference is at most `(2 c + c²) min 1 (δ t)` as soon as `|sᵢ - s| ≤ δ`.
  have hbound (δ : ℝ≥0) (hδ : 0 < δ) : ∀ᶠ i in l,
      dist (∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(νs i : Measure ℝ))
        (∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)) ≤
          (2 * c + c ^ 2) * ∫ t, cutoff δ t ∂(νs i : Measure ℝ) := by
    filter_upwards [hss₀, hνs₀, Metric.tendsto_nhds.1 hs δ hδ] with i hi hνi hδi
    rw [dist_eq_norm, ← integral_sub (hint hs₀ hνi) (hint hi hνi), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((cutoff δ).integrable _).const_mul _) ?_
    filter_upwards [hνi] with t ht
    rw [cutoff_apply, max_eq_left ht, mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · have := norm_sub_le (1 + (t : ℂ) * s)⁻¹ (1 + (t : ℂ) * ss i)⁻¹
      have h₁ := norm_inv_one_add_ofReal_mul_le hz hs₀ ht
      have h₂ := norm_inv_one_add_ofReal_mul_le hz hi ht
      nlinarith [sq_nonneg c]
    · refine (norm_inv_one_add_ofReal_mul_sub_le hz hs₀ hi ht).trans ?_
      have hd : t * ‖s - ss i‖ ≤ δ * t := by
        rw [mul_comm, norm_sub_rev, ← dist_eq_norm]
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg c),
        mul_nonneg hc (mul_nonneg δ.coe_nonneg ht)]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ (2 * c + c ^ 2) *
      ∫ t, cutoff (k + 1 : ℝ≥0)⁻¹ t ∂(ν : Measure ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_integral_cutoff ν).const_mul (2 * c + c ^ 2)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  have hk' := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν
    (cutoff (k + 1 : ℝ≥0)⁻¹)).const_mul (2 * c + c ^ 2)).eventually_lt_const hk
  filter_upwards [hbound (k + 1 : ℝ≥0)⁻¹ (by positivity), hk'] with i h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact h₁.trans_lt h₂

end TauCeti
