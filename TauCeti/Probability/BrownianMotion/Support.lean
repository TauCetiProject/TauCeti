/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.BrownianMotion.Bridge.Support
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Topology.ContinuousMap.RestrictUnit

/-!
# Full support of Wiener measure

The topological support of `TauCeti.wienerMeasure` on `C(ℝ≥0, ℝ)`, for the topology of uniform
convergence on compact sets, is the closed set of paths starting at `0`. So a Brownian motion stays,
with positive probability, within any distance `ε > 0` of a given continuous function vanishing at
`0`, up to any fixed time.

On `[0, 1]` a Brownian path is `X t + t Z`, where `X` is a standard Brownian bridge and `Z` is an
independent standard Gaussian variable. The support of the law of `(X, Z)` is the product of the two
supports, which are known, and this pair is mapped continuously to the Brownian path. Brownian
scaling carries the result to `[0, c]` for every `c > 0`, and every neighbourhood of a path in
`C(ℝ≥0, ℝ)` contains one that depends only on the restriction of paths to such an interval.

## Main results

* `TauCeti.support_wienerMeasure`: the support of Wiener measure is `{ω | ω 0 = 0}`.
* `TauCeti.wienerMeasure_pos_of_isOpen`: open sets that meet the support have positive measure.
* `ProbabilityTheory.IsBrownianReal.measure_forall_abs_sub_lt_pos`: a Brownian motion stays within
  `ε` of `f` on `[0, T]` with positive probability, for `f` continuous on `[0, T]` with `|f 0| < ε`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open ContinuousMap (restrictUnit)
open scoped NNReal

namespace TauCeti

/-- The law of the restriction to `[0, c]` of a Brownian path has every path from `0` in its
support. -/
private theorem restrictUnit_mem_support_map {c : ℝ≥0} (hc : c ≠ 0) {ω : C(ℝ≥0, ℝ)} (hω : ω 0 = 0) :
    restrictUnit c ω ∈ (wienerMeasure.map (restrictUnit c)).support := by
  let S : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ (√(c : ℝ))⁻¹ * ω (c * t), by fun_prop⟩
  let D : C(ℝ≥0, ℝ) → C(I, ℝ) × ℝ := fun ω ↦ (standardBrownianBridgePath ω, ω 1)
  let Φ : C(I, ℝ) × ℝ → C(I, ℝ) := fun p ↦ √(c : ℝ) • (p.1 + p.2 • ⟨((↑) : I → ℝ), by fun_prop⟩)
  have hΦ : Continuous Φ := by fun_prop
  have hS : Measurable S := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (ContinuousMap.measurable_eval (c * t)).const_mul _
  have hD : Measurable D :=
    measurable_standardBrownianBridgePath.prodMk (ContinuousMap.measurable_eval _)
  have hcomp : restrictUnit c = Φ ∘ D ∘ S := by
    ext ω t
    have : √(c : ℝ) ≠ 0 := by positivity
    simp [Φ, D, S, brownianBridge_apply]
    field_simp
    ring
  have hlaw : wienerMeasure.map (restrictUnit c) =
      (standardBrownianBridgeMeasure.prod (gaussianReal 0 1)).map Φ := by
    rw [hcomp, ← Measure.map_map hΦ.measurable (hD.comp hS), ← Measure.map_map hD hS,
      map_scale_wienerMeasure hc, hasLaw_standardBrownianBridgePath_prodMk_eval_one.map_eq]
  rw [hlaw, hcomp]
  refine Measure.mem_support_map_of_continuousAt hΦ.measurable.aemeasurable hΦ.continuousAt ?_
  rw [Measure.support_prod, support_standardBrownianBridgeMeasure, Probability.support_gaussianReal]
  simp [D, S, hω, brownianBridge_apply]

/-- **Full support of Wiener measure.** The topological support of Wiener measure on `C(ℝ≥0, ℝ)`,
with the topology of uniform convergence on compact sets, is the closed set of paths starting at
`0`. -/
@[simp]
theorem support_wienerMeasure : wienerMeasure.support = {ω : C(ℝ≥0, ℝ) | ω 0 = 0} := by
  refine Subset.antisymm (fun ω hω ↦ Measure.eqOn_support_of_ae_eq (by fun_prop) continuous_zero
    ae_eval_zero_wienerMeasure hω) fun ω hω ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨c, hc, V, hV, hVU⟩ := ContinuousMap.mem_nhds_iff_exists_restrictUnit.1 hU
  have hm : Measurable (restrictUnit (E := ℝ) c) := by fun_prop
  have h := (Measure.mem_support_iff_forall _).1 (restrictUnit_mem_support_map hc hω) _
    (interior_mem_nhds.2 hV)
  rw [Measure.map_apply hm isOpen_interior.measurableSet] at h
  exact h.trans_le (measure_mono ((preimage_mono interior_subset).trans hVU))

/-- Every open set of paths containing a path that starts at `0` has positive Wiener measure. By
`TauCeti.eq_wienerMeasure_of_isPreBrownianReal` this applies to every measure on `C(ℝ≥0, ℝ)` under
which the coordinate process is a Brownian motion. -/
theorem wienerMeasure_pos_of_isOpen {U : Set C(ℝ≥0, ℝ)} (hU : IsOpen U) {ω : C(ℝ≥0, ℝ)}
    (hωU : ω ∈ U) (hω : ω 0 = 0) : 0 < wienerMeasure U :=
  (Measure.mem_support_iff_forall ω).1 (support_wienerMeasure.symm ▸ hω) U (hU.mem_nhds hωU)

/-- A Brownian motion stays within `ε` of `f` on `[0, T]` with positive probability, for every
function `f` continuous on `[0, T]` with `|f 0| < ε`. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.measure_forall_abs_sub_lt_pos {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {f : ℝ≥0 → ℝ} {T : ℝ≥0} (hf : ContinuousOn f (Iic T)) {ε : ℝ} (hf0 : |f 0| < ε) :
    0 < P {ω | ∀ t ≤ T, |B t ω - f t| < ε} := by
  obtain ⟨W, hWm, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  let F : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨(W · ω), hWc ω⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hWm t).measurable
  let g : C(ℝ≥0, ℝ) := ⟨fun t ↦ f (min t T),
    hf.comp_continuous (by fun_prop) fun t ↦ min_le_right t T⟩
  let U : Set C(ℝ≥0, ℝ) := (fun η ↦ η - g) ⁻¹' {η | MapsTo η (Iic T) (Metric.ball 0 ε)}
  have hTc : IsCompact (Iic T) := Icc_bot (a := T) ▸ isCompact_Icc
  have hU : IsOpen U :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hTc Metric.isOpen_ball).preimage (by fun_prop)
  have hpos : 0 < wienerMeasure U := by
    refine wienerMeasure_pos_of_isOpen hU (ω := g - ContinuousMap.const _ (f 0)) ?_ (by simp [g])
    intro t _
    simpa [U] using hf0
  have hlaw : P.map F = wienerMeasure := hW.toIsPreBrownianReal.map_eq_wienerMeasure (F := F)
  rw [← hlaw, Measure.map_apply hF hU.measurableSet] at hpos
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hWB] with ω hω hωU t ht
  have h := hωU ht
  simpa [F, g, hω, min_eq_left ht] using h

end TauCeti
