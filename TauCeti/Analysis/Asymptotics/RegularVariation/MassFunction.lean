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
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Integrals against measures with a regularly varying mass function

Let `μ` be a measure on `ℝ≥0` whose mass function `V x = μ [0, x]` is regularly varying at `∞` with
index `ρ > 0`. Then `V (t w) / V t → w ^ ρ`: seen at scale `t` and normalized by `V t`, the measure
`μ` looks like the measure with density `ρ w ^ (ρ - 1)` on `(0, ∞)`. This file turns that statement
about masses into one about integrals: for `f t → g` uniformly on `[0, s]`, with `g` continuous,

```text
(V t)⁻¹ ∫_{p ≤ s t} f t (p / t) dμ(p) → ∫₀ˢ g w · ρ w ^ (ρ - 1) dw.
```

The functions `f t` may vary with the scale, as they do when the integrand is itself a ratio
`U (t x) / U t` of values of a regularly varying function, which converges uniformly on compact
subsets of `(0, ∞)`. Renewal measures of laws with infinite mean are the main example of `μ`.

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

/-- The mass of `(x, ∞)` for the measure with density `ρ w ^ (ρ - 1)` on `(0, s]`. -/
private theorem measureReal_withDensity_rpow_Ioi (hρ : 0 < ρ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ((volume.restrict (Ioc 0 s)).withDensity
      fun w ↦ ENNReal.ofReal (ρ * w ^ (ρ - 1))).real (Ioi x) =
      s ^ ρ - max (min x s) 0 ^ ρ := by
  have ha : max (min x s) 0 ≤ s := max_le (min_le_right _ _) hs
  have hset : Ioi x ∩ Ioc 0 s = Ioc (max (min x s) 0) s := by
    ext w
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff, min_lt_iff]
    grind
  have hint : IntegrableOn (fun w : ℝ ↦ ρ * w ^ (ρ - 1)) (Ioc (max (min x s) 0) s) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ρ).1
  rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hset, ← integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun w hw ↦
        mul_nonneg hρ.le (Real.rpow_nonneg ((le_max_right _ _).trans hw.1.le) _)))
      hint.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul,
    integral_rpow (.inl (by linarith)), sub_add_cancel, mul_div_cancel₀ _ hρ.ne']

/-- The mass which `μ`, cut off at `s t` and seen at scale `t`, gives to `(x, ∞)`. -/
private theorem measureReal_map_div_restrict_Ioi {t s : ℝ} (ht : 0 < t)
    (hfin : μ {p : ℝ≥0 | (p : ℝ) ≤ t * s} ≠ ∞) (x : ℝ) :
    ((μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}).map fun p : ℝ≥0 ↦ (p : ℝ) / t).real (Ioi x) =
      massFunction μ (t * s) - massFunction μ (t * min x s) := by
  have hmeas (y : ℝ) : MeasurableSet {p : ℝ≥0 | (p : ℝ) ≤ y} :=
    measurableSet_le measurable_coe_nnreal_real measurable_const
  have hsub : {p : ℝ≥0 | (p : ℝ) ≤ t * min x s} ⊆ {p : ℝ≥0 | (p : ℝ) ≤ t * s} := fun p hp ↦
    le_trans hp (mul_le_mul_of_nonneg_left (min_le_right x s) ht.le)
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    measureReal_restrict_apply ((by fun_prop : Measurable fun p : ℝ≥0 ↦ (p : ℝ) / t)
      measurableSet_Ioi), massFunction_def, massFunction_def,
    ← measureReal_sdiff hsub (hmeas _) hfin]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, Set.mem_sdiff, lt_div_iff₀' ht,
    mul_min_of_nonneg _ _ ht.le, le_min_iff, not_and, not_le]
  grind

/-- The convergence of integrals for a fixed bounded continuous function, by the convergence of the
masses of half-lines. -/
private theorem IsRegularlyVarying.tendsto_setIntegral_boundedContinuousFunction
    (h : IsRegularlyVarying ρ (massFunction μ)) (hfin : ∀ r : ℝ, μ {p : ℝ≥0 | (p : ℝ) ≤ r} ≠ ∞)
    (hρ : 0 < ρ) {s : ℝ} (hs : 0 ≤ s) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t ↦ (∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, f (p / t) ∂μ) / massFunction μ t) atTop
      (𝓝 (∫ w in (0 : ℝ)..s, f w * (ρ * w ^ (ρ - 1)))) := by
  have hV := h.tendsto_massFunction_mul_div hρ
  set V := massFunction μ
  -- The rescaled measures, and their limit.
  let ν (t : ℝ) : Measure ℝ :=
    ENNReal.ofReal (V t)⁻¹ • (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}).map fun p : ℝ≥0 ↦ (p : ℝ) / t
  let ν₀ : Measure ℝ :=
    (volume.restrict (Ioc 0 s)).withDensity fun w ↦ ENNReal.ofReal (ρ * w ^ (ρ - 1))
  have hint : IntegrableOn (fun w : ℝ ↦ ρ * w ^ (ρ - 1)) (Ioc 0 s) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ρ).1
  have hν₀ : IsFiniteMeasure ν₀ := isFiniteMeasure_withDensity_ofReal hint.2
  have (t : ℝ) : IsFiniteMeasure (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}) :=
    isFiniteMeasure_restrict.2 (hfin _)
  have hν (t : ℝ) : IsFiniteMeasure (ν t) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  -- Convergence of the masses of the half-lines.
  have hmass (x : ℝ) : Tendsto (fun t ↦ (ν t).real (Ioi x)) atTop (𝓝 (ν₀.real (Ioi x))) := by
    rw [measureReal_withDensity_rpow_Ioi hρ hs]
    have hlim := (hV s).sub (hV (min x s))
    rw [max_eq_left hs] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [measureReal_ennreal_smul_apply, measureReal_map_div_restrict_Ioi ht (hfin _),
      ENNReal.toReal_ofReal (inv_nonneg.2 (massFunction_nonneg μ t)), ← sub_div, div_eq_inv_mul]
  -- All the measures are carried by `[0, ∞)`, so nothing is lost on `(-1, ∞)`.
  have key := tendsto_setIntegral_Ioi_of_tendsto_measureReal_Ioi (r := -1)
    (fun t ↦ measure_ne_top (ν t) _) (measure_ne_top ν₀ _) (fun x _ ↦ hmass x) f
  have hlim : ∫ w in Ioi (-1), f w ∂ν₀ = ∫ w in (0 : ℝ)..s, f w * (ρ * w ^ (ρ - 1)) := by
    have hsub : Ioc 0 s ∩ Ioi (-1) = Ioc 0 s :=
      inter_eq_left.2 fun w hw ↦ neg_one_lt_zero.trans hw.1
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, hsub,
      intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hρ.le (Real.rpow_nonneg hw.1.le _)), smul_eq_mul,
      mul_comm]
  rw [hlim] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hpre : (fun p : ℝ≥0 ↦ (p : ℝ) / t) ⁻¹' Ioi (-1) = univ :=
    eq_univ_of_forall fun p ↦ neg_one_lt_zero.trans_le (div_nonneg p.coe_nonneg ht.le)
  rw [Measure.restrict_smul, integral_smul_measure,
    setIntegral_map measurableSet_Ioi f.continuous.aestronglyMeasurable (by fun_prop), hpre,
    Measure.restrict_univ, ENNReal.toReal_ofReal (inv_nonneg.2 (massFunction_nonneg μ t)),
    smul_eq_mul, div_eq_inv_mul]

/-- Replacing the integrand by one within `η` of it on `[0, s]` changes the integral over
`{p | p ≤ t s}` by at most `η` times the mass of that set. -/
private theorem norm_setIntegral_comp_div_sub_le {t s η : ℝ} (ht : 0 < t)
    (hfin : μ {p : ℝ≥0 | (p : ℝ) ≤ t * s} ≠ ∞) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable (fun p : ℝ≥0 ↦ f (p / t)) (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}))
    (g : ℝ →ᵇ ℝ) (hfg : ∀ w ∈ Icc 0 s, ‖f w - g w‖ ≤ η) :
    ‖(∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, f (p / t) ∂μ) -
      ∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, g (p / t) ∂μ‖ ≤ η * massFunction μ (t * s) := by
  have : IsFiniteMeasure (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}) :=
    isFiniteMeasure_restrict.2 hfin
  have hbound : ∀ᵐ p : ℝ≥0 ∂μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s},
      ‖f (p / t) - g (p / t)‖ ≤ η :=
    ae_restrict_of_forall_mem (measurableSet_le measurable_coe_nnreal_real measurable_const)
      fun p hp ↦ hfg _ ⟨by positivity, (div_le_iff₀' ht).2 hp⟩
  have hg : Integrable (fun p : ℝ≥0 ↦ g (p / t)) (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}) :=
    .of_bound (g.continuous.comp (by fun_prop)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun p ↦ g.norm_coe_le_norm _)
  have hf' : Integrable (fun p : ℝ≥0 ↦ f (p / t)) (μ.restrict {p : ℝ≥0 | (p : ℝ) ≤ t * s}) := by
    simpa using (Integrable.of_bound (hf.sub hg.aestronglyMeasurable) _ hbound).add hg
  rw [← integral_sub hf' hg, massFunction_def, ← measureReal_restrict_apply_univ]
  exact norm_integral_le_of_norm_le_const hbound

/-- **Integrals against a measure with a regularly varying mass function.** Let the mass function
`V` of a measure `μ` on `ℝ≥0` be regularly varying with index `ρ > 0`, and let `f t → g` uniformly
on `[0, s]` as `t → ∞`, with `g` continuous on `[0, s]`. Then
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
  -- Extend `g` to a bounded continuous function on the line.
  let g' : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨(Icc 0 s).domRestrict g, hg.domRestrict⟩ |>.compContinuous
      ⟨projIcc 0 s hs, continuous_projIcc⟩
  have hg' {w : ℝ} (hw : w ∈ Icc 0 s) : g' w = g w := by
    simp [g', projIcc_of_mem hs hw, ContinuousMap.coe_mk]
  have hgint : ∫ w in (0 : ℝ)..s, g' w * (ρ * w ^ (ρ - 1)) =
      ∫ w in (0 : ℝ)..s, g w * (ρ * w ^ (ρ - 1)) :=
    intervalIntegral.integral_congr fun w hw ↦ by rw [hg' (uIcc_of_le hs ▸ hw)]
  rw [← hgint]
  have hlim := h.tendsto_setIntegral_boundedContinuousFunction hfin hρ hs g'
  -- The error made by replacing `f t` by `g` is at most `ε V (t s) / V t`.
  suffices hdiff : Tendsto (fun t ↦ (∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, f t (p / t) ∂μ) /
      massFunction μ t - (∫ p in {p : ℝ≥0 | (p : ℝ) ≤ t * s}, g' (p / t) ∂μ) / massFunction μ t)
      atTop (𝓝 0) by
    simpa using hdiff.add hlim
  have hVs := h.tendsto_massFunction_mul_div hρ s
  set C := max s 0 ^ ρ + 1
  have hC : 0 < C := by positivity
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hfg (ε / (2 * C)) (by positivity),
    hVs.eventually_lt_const (lt_add_one _), h.eventually_pos, eventually_gt_atTop 0]
    with t hft hfgt hVt hVpos ht
  have hle := norm_setIntegral_comp_div_sub_le ht (hfin (t * s)) hft g' fun w hw ↦ by
    rw [hg' hw, ← dist_eq_norm, dist_comm]
    exact (hfgt w hw).le
  rw [dist_zero_right, ← sub_div, norm_div, Real.norm_of_nonneg hVpos.le, div_lt_iff₀ hVpos]
  calc _ ≤ ε / (2 * C) * massFunction μ (t * s) := hle
    _ ≤ ε / (2 * C) * (C * massFunction μ t) := by
      gcongr
      exact ((div_lt_iff₀ hVpos).1 hVt).le
    _ = ε / 2 * massFunction μ t := by field_simp
    _ < ε * massFunction μ t := by gcongr; linarith

end TauCeti
