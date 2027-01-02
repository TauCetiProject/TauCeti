/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.WithDensity.Rpow

/-!
# Integrals against measures with a regularly varying mass function

Let `μ` be a measure on `ℝ≥0` whose mass function `V x = μ [0, x]` is regularly varying at `∞` with
index `ρ > 0`. Then `V (t w) / V t → w ^ ρ`: seen at scale `t` and normalized by `V t`, the measure
`μ` looks like the measure with density `ρ w ^ (ρ - 1)` on `(0, ∞)`. This file turns that statement
about masses into one about integrals: for `f t → g` uniformly on `[0, s]`, with `g` continuous and
the rescaled integrands `p ↦ f t (p / t)` almost everywhere strongly measurable for large `t`,

```text
(V t)⁻¹ ∫_{p ≤ s t} f t (p / t) dμ(p) → ∫₀ˢ g w · ρ w ^ (ρ - 1) dw.
```

The functions `f t` may vary with the scale, as they do when the integrand is itself a ratio
`U (t x) / U t` of values of a measurable regularly varying function `U`, which converges uniformly
on compact subsets of `(0, ∞)`. Renewal measures of laws with infinite mean are the main example of
`μ`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_massFunction_mul_div`: `V (t y) / V t → (max y 0) ^ ρ` for
  every real `y`.
* `TauCeti.IsRegularlyVarying.tendsto_setIntegral_comp_div_div_massFunction`: the convergence of
  integrals displayed above.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §§1.5, 8.6.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

variable {μ : Measure ℝ≥0} {ρ : ℝ}

/-- If the mass function `V` of a measure on `ℝ≥0` is regularly varying with index `ρ > 0`, then
`V (t y) / V t → (max y 0) ^ ρ` for every real `y`: the limit is `y ^ ρ` for `y ≥ 0`, including
`y = 0`, and `0` for `y < 0`. -/
theorem IsRegularlyVarying.tendsto_massFunction_mul_div
    (h : IsRegularlyVarying ρ (massFunction μ)) (hρ : 0 < ρ) (y : ℝ) :
    Tendsto (fun t ↦ massFunction μ (t * y) / massFunction μ t) atTop (𝓝 (max y 0 ^ ρ)) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_right hy.le, Real.zero_rpow hρ.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [massFunction_of_neg μ (mul_neg_of_pos_of_neg ht hy), zero_div]
  · simpa [Real.zero_rpow hρ.ne'] using
      (h.tendsto_atTop (measurable_massFunction μ) hρ).const_div_atTop (massFunction μ 0)
  · simpa only [max_eq_left hy.le] using h.tendsto_div y hy

/-- **Narrow convergence of the rescaled measures.** Cut off at `t s`, seen at scale `t` and
normalized by `V t`, the measure `μ` converges narrowly to the measure with density `ρ w ^ (ρ - 1)`
on `(0, s]`. -/
private theorem IsRegularlyVarying.tendsto_finiteMeasure_map_div
    (h : IsRegularlyVarying ρ (massFunction μ)) (hfin : ∀ r : ℝ, μ {p : ℝ≥0 | (p : ℝ) ≤ r} ≠ ∞)
    (hρ : 0 < ρ) {s : ℝ} (hs : 0 ≤ s) {ν : ℝ → FiniteMeasure ℝ} {ν₀ : FiniteMeasure ℝ}
    (hν : ∀ t, (ν t : Measure ℝ) = ENNReal.ofReal (massFunction μ t)⁻¹ •
      (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}).map fun p : ℝ≥0 ↦ (p : ℝ) / t)
    (hν₀ : (ν₀ : Measure ℝ) =
      (volume.restrict (Ioc 0 s)).withDensity fun w ↦ ENNReal.ofReal (ρ * w ^ (ρ - 1))) :
    Tendsto ν atTop (𝓝 ν₀) := by
  have hV := h.tendsto_massFunction_mul_div hρ
  -- Convergence of the masses of the half-lines.
  have hmass (x : ℝ) : Tendsto (fun t ↦ (ν t : Measure ℝ).real (Ioi x)) atTop
      (𝓝 ((ν₀ : Measure ℝ).real (Ioi x))) := by
    rw [hν₀, measureReal_withDensity_rpow_Ioi hρ hs]
    have hlim := (hV s).sub (hV (min x s))
    rw [max_eq_left hs] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hν, measureReal_ennreal_smul_apply, measureReal_map_div_restrict_Ioi ht (hfin _),
      ENNReal.toReal_ofReal (inv_nonneg.2 (massFunction_nonneg μ t)), ← sub_div, div_eq_inv_mul]
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  -- All the measures are carried by `[0, ∞)`, so nothing is lost on `(-1, ∞)`.
  have key := tendsto_setIntegral_Ioi_of_tendsto_measureReal_Ioi (r := -1)
    (fun t ↦ measure_ne_top (ν t : Measure ℝ) _) (measure_ne_top (ν₀ : Measure ℝ) _)
    (fun x _ ↦ hmass x) f
  have hae : ∀ᵐ w ∂(ν₀ : Measure ℝ), w ∈ Ioi (-1) := by
    rw [hν₀]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ neg_one_lt_zero.trans hw.1)
  rw [Measure.restrict_eq_self_of_ae_mem hae] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have haet : ∀ᵐ w ∂(ν t : Measure ℝ), w ∈ Ioi (-1) := by
    rw [hν]
    exact Measure.ae_smul_measure ((ae_map_iff (by fun_prop) measurableSet_Ioi).2 <|
      ae_of_all _ fun p ↦ neg_one_lt_zero.trans_le (div_nonneg p.coe_nonneg ht.le)) _
  rw [Measure.restrict_eq_self_of_ae_mem haet]

/-- **Integrals against a measure with a regularly varying mass function.** Let the mass function
`V` of a measure `μ` on `ℝ≥0` be regularly varying with index `ρ > 0`, and let `f t → g` uniformly
on `[0, s]` as `t → ∞`, with `g` continuous on `[0, s]`. Suppose that, for all large `t`, the
rescaled integrand `p ↦ f t (p / t)` is almost everywhere strongly measurable for `μ` on
`{p | p ≤ t s}`. Then
`(V t)⁻¹ ∫_{p ≤ t s} f t (p / t) dμ(p) → ∫₀ˢ g w · ρ w ^ (ρ - 1) dw`. -/
theorem IsRegularlyVarying.tendsto_setIntegral_comp_div_div_massFunction
    (h : IsRegularlyVarying ρ (massFunction μ)) (hρ : 0 < ρ) {s : ℝ} (hs : 0 ≤ s)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (fun p : ℝ≥0 ↦ f t (p / t))
      (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}))
    (hg : ContinuousOn g (Icc 0 s)) (hfg : TendstoUniformlyOn f g atTop (Icc 0 s)) :
    Tendsto (fun t ↦ (∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, f t (p / t) ∂μ) / massFunction μ t) atTop
      (𝓝 (∫ w in (0 : ℝ)..s, g w * (ρ * w ^ (ρ - 1)))) := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_frequently_massFunction_ne_zero
    (h.eventually_pos.mono fun _ ↦ ne_of_gt).frequently
  have hfin (r : ℝ) : μ {p : ℝ≥0 | (p : ℝ) ≤ r} ≠ ∞ := by
    simpa only [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic, preimage,
      mem_Iic] using μ.map_coe_nnreal_Iic_ne_top r
  -- The rescaled measures, and their limit.
  have (t : ℝ) : IsFiniteMeasure (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}) :=
    isFiniteMeasure_restrict.2 (hfin _)
  let ν (t : ℝ) : FiniteMeasure ℝ := ⟨ENNReal.ofReal (massFunction μ t)⁻¹ •
    (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}).map fun p : ℝ≥0 ↦ (p : ℝ) / t,
    Measure.smul_finite _ ENNReal.ofReal_ne_top⟩
  let ν₀ : FiniteMeasure ℝ :=
    ⟨(volume.restrict (Ioc 0 s)).withDensity fun w ↦ ENNReal.ofReal (ρ * w ^ (ρ - 1)),
      isFiniteMeasure_withDensity_ofReal
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ρ).1.2⟩
  -- Extend the functions from `[0, s]` to the line by composition with the projection.
  let g' : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨(Icc 0 s).domRestrict g, hg.domRestrict⟩ |>.compContinuous
      ⟨projIcc 0 s hs, continuous_projIcc⟩
  have hunif : TendstoUniformly (fun t w ↦ f t (projIcc 0 s hs w)) g' atTop :=
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 hfg).comp (projIcc 0 s hs)
  have hproj {t : ℝ} (ht : 0 < t) {p : ℝ≥0} (hp : (p : ℝ) ≤ t * s) :
      (projIcc 0 s hs (p / t) : ℝ) = p / t :=
    congrArg Subtype.val (projIcc_of_mem hs ⟨by positivity, (div_le_iff₀' ht).2 hp⟩)
  have hset (t : ℝ) : MeasurableSet {p : ℝ≥0 | (p : ℝ) ≤ t * s} :=
    measurableSet_le measurable_coe_nnreal_real measurable_const
  have hemb {t : ℝ} (ht : 0 < t) : MeasurableEmbedding fun p : ℝ≥0 ↦ (p : ℝ) / t := by
    simpa only [Function.comp_def, div_eq_mul_inv] using
      (measurableEmbedding_mulRight₀ (inv_ne_zero ht.ne')).comp
        NNReal.isClosedEmbedding_coe.measurableEmbedding
  have key := FiniteMeasure.tendsto_integral_of_tendstoUniformly
    (h.tendsto_finiteMeasure_map_div hfin hρ hs (ν := ν) (ν₀ := ν₀) (fun _ ↦ rfl) rfl) hunif (by
      filter_upwards [hf, eventually_gt_atTop 0] with t hft ht
      refine ((hemb ht).aestronglyMeasurable_map_iff.2 (hft.congr ?_)).smul_measure _
      exact ae_restrict_of_forall_mem (hset t) fun p hp ↦ by simp only [Function.comp, hproj ht hp])
  have hlim : ∫ w, g' w ∂(ν₀ : Measure ℝ) = ∫ w in (0 : ℝ)..s, g w * (ρ * w ^ (ρ - 1)) := by
    rw [FiniteMeasure.toMeasure_mk, TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦
        mul_nonneg hρ.le (Real.rpow_nonneg hw.1.le _)), intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    simp [g', projIcc_of_mem hs (Ioc_subset_Icc_self hw), mul_comm]
  rw [hlim] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [FiniteMeasure.toMeasure_mk, integral_smul_measure, (hemb ht).integral_map,
    ENNReal.toReal_ofReal (inv_nonneg.2 (massFunction_nonneg μ t)), smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact setIntegral_congr_fun (hset t) fun p hp ↦ by simp only [hproj ht hp]

end TauCeti
