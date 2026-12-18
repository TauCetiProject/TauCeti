/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.OrbitChart.Volume
public import TauCeti.MeasureTheory.Measure.Haar.ChartCovolume.Basic
import TauCeti.Data.ENNReal.Inv

/-!
# Bounds for the covolume of an orbit chart

Assume that the action in chart coordinates is continuous, the radius is positive,
the translations preserve the measure and that the chart is
injective on `closedBall 0 (K * (K * r))`. The chart covolume is positive if
the image of `closedBall 0 (K * r)` has finite mass. It is finite if the
image of `closedBall 0 r` has positive mass. For this second conclusion,
injectivity of the group chart suffices.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Set Metric TauCeti Topology
open scoped ENNReal NNReal

namespace MeasureTheory.HasChartBounds

variable {ι : Type*} [Fintype ι] {G X : Type*} [Group G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  [MulAction G X] {μ : Measure X} [SFinite μ]
  {f : (ι → ℝ) → G} {p : (ι → ℝ) → (ι → ℝ) → ι → ℝ}
  {K : ℝ≥0} {r : ℝ} {y : X} (h : HasChartBounds f p K r) (hr : 0 < r)
  (hf : Continuous (fun u : (ι → ℝ) × X ↦ f u.1 • u.2))
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
  (hi : InjOn (fun z ↦ f z • y) (closedBall 0 (K * (K * r))))

include h hr hf hμ

include hi in
/-- A lower bound in terms of the mass of the larger chart. -/
theorem le_chartCovolume :
    volume (closedBall (0 : ι → ℝ) r) /
      ((K : ℝ≥0∞) ^ Fintype.card ι * μ ((fun z ↦ f z • y) '' closedBall 0 (K * r))) ≤
    volume.chartCovolume μ (fun z ↦ f z • y) 0 := by
  rw [Measure.chartCovolume_def]
  have hK : (0 : ℝ≥0∞) < K := by exact_mod_cast (h.K_pos hr)
  by_cases ht : μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) = ∞
  · rw [ht, ENNReal.mul_top (pow_ne_zero _ hK.ne'), ENNReal.div_top]
    exact bot_le
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  refine eventually_shrinkingCompactNhds.mpr
    ⟨closedBall 0 r, closedBall_mem_nhds _ hr, fun s hs _ hn ↦ ?_⟩
  by_cases hz : μ ((fun z ↦ f z • y) '' s) = 0
  · rw [hz, ENNReal.div_zero (volume.measure_pos_of_mem_nhds hn).ne']
    exact le_top
  have hd := measure_mono (μ := μ) (image_mono (f := fun z ↦ f z • y)
    (hs.trans (closedBall_subset_closedBall
      h.le_mul)))
  have hp := (pos_iff_ne_zero.mpr hz).trans_le hd
  apply (ENNReal.div_le_div_iff_mul_le_mul (mul_ne_zero (pow_ne_zero _ hK.ne') hp.ne')
    (ENNReal.mul_ne_top (by finiteness) ht) hz (ne_top_of_le_ne_top ht hd)).mpr
  exact le_trans (le_of_eq (mul_comm _ _))
    ((h.measure_image_mul_volume_closedBall_le hf hμ hi hs).trans_eq (by ac_rfl))

variable (hj : InjOn f (closedBall 0 (K * (K * r))))

include hj in
/-- An upper bound in terms of the mass of the original chart. -/
theorem chartCovolume_le :
    volume.chartCovolume μ (fun z ↦ f z • y) 0 ≤
      (K : ℝ≥0∞) ^ Fintype.card ι * volume (closedBall (0 : ι → ℝ) (K * r)) /
        μ ((fun z ↦ f z • y) '' closedBall 0 r) := by
  rw [Measure.chartCovolume_def]
  have hK : (0 : ℝ≥0∞) < K := by exact_mod_cast (h.K_pos hr)
  have hD : 0 < volume (closedBall (0 : ι → ℝ) (K * r)) :=
    volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _
      (mul_pos (by exact_mod_cast (h.K_pos hr)) hr))
  by_cases hz : μ ((fun z ↦ f z • y) '' closedBall 0 r) = 0
  · rw [hz, ENNReal.div_zero (mul_ne_zero (pow_ne_zero _ hK.ne') hD.ne')]
    exact le_top
  refine limsup_le_of_le (by isBoundedDefault) ?_
  refine eventually_shrinkingCompactNhds.mpr
    ⟨closedBall 0 r, closedBall_mem_nhds _ hr, fun s hs hc hn ↦ ?_⟩
  have hp := h.measure_image_pos_of_mem_nhds hf hμ hj (pos_iff_ne_zero.mpr hz)
    hs hc.measurableSet.nullMeasurableSet hn
  by_cases ht : μ ((fun z ↦ f z • y) '' s) = ∞
  · rw [ht, ENNReal.div_top]
    exact bot_le
  have hfin : μ ((fun z ↦ f z • y) '' closedBall 0 r) ≠ ∞ := by
    intro he
    have hb := h.volume_mul_measure_image_closedBall_le (y := y) hf hμ hj
      hc.measurableSet.nullMeasurableSet hs
    rw [he, ENNReal.mul_top (volume.measure_pos_of_mem_nhds hn).ne'] at hb
    exact ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top ht (isCompact_closedBall _ _).measure_lt_top.ne) (top_unique hb)
  apply (ENNReal.div_le_div_iff_mul_le_mul hp.ne' ht hz hfin).mpr
  exact (h.volume_mul_measure_image_closedBall_le (y := y) hf hμ hj
      hc.measurableSet.nullMeasurableSet hs).trans_eq (by ac_rfl)

include hi in
/-- The covolume of the orbit chart is positive. -/
theorem chartCovolume_pos
    (hfin : μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) ≠ ∞) :
    0 < volume.chartCovolume μ (fun z ↦ f z • y) 0 :=
  lt_of_lt_of_le (ENNReal.div_pos
    (volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ hr)).ne'
    (ENNReal.mul_ne_top (by finiteness) hfin))
    (h.le_chartCovolume hr hf hμ hi)

variable (hm : 0 < μ ((fun z ↦ f z • y) '' closedBall 0 r))

include hj hm in
/-- The covolume of the orbit chart is finite. -/
theorem chartCovolume_ne_top : volume.chartCovolume μ (fun z ↦ f z • y) 0 ≠ ∞ :=
  (lt_of_le_of_lt (h.chartCovolume_le hr hf hμ hj)
    (ENNReal.div_lt_top (ENNReal.mul_ne_top (by finiteness)
      (isCompact_closedBall _ _).measure_lt_top.ne) hm.ne')).ne

end MeasureTheory.HasChartBounds
