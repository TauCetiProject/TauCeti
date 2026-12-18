/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.OrbitChart.Volume
public import TauCeti.MeasureTheory.Measure.Haar.ChartCovolume

/-!
# Bounds for the covolume of an orbit chart

Assume that the translations preserve the measure and that the chart is
injective on `closedBall 0 (K * (K * r))`. The chart covolume is positive if
the image of `closedBall 0 (K * r)` has finite mass. It is finite if the
image of `closedBall 0 r` has positive mass.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Set Metric TauCeti Topology
open scoped ENNReal NNReal

namespace MeasureTheory.HasChartBounds

variable {k : ℕ} {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [SFinite μ]
  {f : (Fin k → ℝ) → G} {p : (Fin k → ℝ) → (Fin k → ℝ) → Fin k → ℝ}
  {K : ℝ≥0} {r : ℝ} {y : X} (h : HasChartBounds f p K r)
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
  (hi : InjOn (fun z ↦ f z • y) (closedBall 0 (K * (K * r))))
  (hm : 0 < μ ((fun z ↦ f z • y) '' closedBall 0 r))

include h in
/-- The distortion bound is positive. -/
theorem K_pos : 0 < K := zero_lt_one.trans_le h.one_le

private theorem div_le_div_of_mul_le_mul {a b c d : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ∞)
    (hd : d ≠ 0) (hd' : d ≠ ∞) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [ENNReal.div_le_iff_le_mul (.inl hb) (.inl hb'),
    mul_comm (_ / _), ← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hd) (.inl hd')]
  exact h.trans_eq (mul_comm _ _)

include h hi hμ

include hm in
/-- Each measurable neighborhood inside the chart has positive mass. -/
theorem measure_image_pos_of_mem_nhds {s : Set (Fin k → ℝ)}
    (hs : s ⊆ closedBall 0 r) (hc : MeasurableSet s) (hn : s ∈ 𝓝 0) :
    0 < μ ((fun z ↦ f z • y) '' s) := by
  by_contra! he
  have hp := (ENNReal.mul_pos (volume.measure_pos_of_mem_nhds hn).ne' hm.ne').trans_le
    (h.volume_mul_measure_image_closedBall_le hμ hi hc hs)
  rw [nonpos_iff_eq_zero.mp he, zero_mul, mul_zero] at hp
  exact lt_irrefl _ hp

/-- A lower bound in terms of the mass of the larger chart. -/
theorem le_chartCovolume :
    volume (closedBall (0 : Fin k → ℝ) r) /
      ((K : ℝ≥0∞) ^ k * μ ((fun z ↦ f z • y) '' closedBall 0 (K * r))) ≤
    volume.chartCovolume μ (fun z ↦ f z • y) 0 := by
  rw [Measure.chartCovolume_def]
  have hK : (0 : ℝ≥0∞) < K := by exact_mod_cast h.K_pos
  by_cases ht : μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) = ∞
  · rw [ht, ENNReal.mul_top (pow_ne_zero _ hK.ne'), ENNReal.div_top]
    exact bot_le
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  refine eventually_shrinkingCompactNhds.mpr
    ⟨closedBall 0 r, closedBall_mem_nhds _ h.pos, fun s hs hc hn ↦ ?_⟩
  by_cases hz : μ ((fun z ↦ f z • y) '' s) = 0
  · rw [hz, ENNReal.div_zero (volume.measure_pos_of_mem_nhds hn).ne']
    exact le_top
  have hd := measure_mono (μ := μ) (image_mono (f := fun z ↦ f z • y)
    (hs.trans (closedBall_subset_closedBall
      (le_mul_of_one_le_left h.pos.le (by exact_mod_cast h.one_le) : r ≤ K * r))))
  have hp := (pos_iff_ne_zero.mpr hz).trans_le hd
  apply div_le_div_of_mul_le_mul (mul_ne_zero (pow_ne_zero _ hK.ne') hp.ne')
    (ENNReal.mul_ne_top (by finiteness) ht) hz (ne_top_of_le_ne_top ht hd)
  exact le_trans (le_of_eq (mul_comm _ _))
    ((h.measure_image_mul_volume_closedBall_le hμ hi hc.measurableSet hs).trans_eq (by ac_rfl))

/-- An upper bound in terms of the mass of the original chart. -/
theorem chartCovolume_le :
    volume.chartCovolume μ (fun z ↦ f z • y) 0 ≤
      (K : ℝ≥0∞) ^ k * volume (closedBall (0 : Fin k → ℝ) (K * r)) /
        μ ((fun z ↦ f z • y) '' closedBall 0 r) := by
  rw [Measure.chartCovolume_def]
  have hK : (0 : ℝ≥0∞) < K := by exact_mod_cast h.K_pos
  have hD : 0 < volume (closedBall (0 : Fin k → ℝ) (K * r)) :=
    volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _
      (mul_pos (by exact_mod_cast h.K_pos) h.pos))
  by_cases hz : μ ((fun z ↦ f z • y) '' closedBall 0 r) = 0
  · rw [hz, ENNReal.div_zero (mul_ne_zero (pow_ne_zero _ hK.ne') hD.ne')]
    exact le_top
  refine limsup_le_of_le (by isBoundedDefault) ?_
  refine eventually_shrinkingCompactNhds.mpr
    ⟨closedBall 0 r, closedBall_mem_nhds _ h.pos, fun s hs hc hn ↦ ?_⟩
  have hp := h.measure_image_pos_of_mem_nhds hμ hi (pos_iff_ne_zero.mpr hz) hs hc.measurableSet hn
  by_cases ht : μ ((fun z ↦ f z • y) '' s) = ∞
  · rw [ht, ENNReal.div_top]
    exact bot_le
  have hfin : μ ((fun z ↦ f z • y) '' closedBall 0 r) ≠ ∞ := by
    intro he
    have hb := h.volume_mul_measure_image_closedBall_le hμ hi hc.measurableSet hs
    rw [he, ENNReal.mul_top (volume.measure_pos_of_mem_nhds hn).ne'] at hb
    exact ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top ht (isCompact_closedBall _ _).measure_lt_top.ne) (top_unique hb)
  apply div_le_div_of_mul_le_mul hp.ne' ht hz hfin
  exact (h.volume_mul_measure_image_closedBall_le hμ hi hc.measurableSet hs).trans_eq (by ac_rfl)

/-- The covolume of the orbit chart is positive. -/
theorem chartCovolume_pos
    (hfin : μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) ≠ ∞) :
    0 < volume.chartCovolume μ (fun z ↦ f z • y) 0 :=
  lt_of_lt_of_le (ENNReal.div_pos
    (volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ h.pos)).ne'
    (ENNReal.mul_ne_top (by finiteness) hfin))
    (h.le_chartCovolume hμ hi)

include hm in
/-- The covolume of the orbit chart is finite. -/
theorem chartCovolume_ne_top : volume.chartCovolume μ (fun z ↦ f z • y) 0 ≠ ∞ :=
  (lt_of_le_of_lt (h.chartCovolume_le hμ hi)
    (ENNReal.div_lt_top (ENNReal.mul_ne_top (by finiteness)
      (isCompact_closedBall _ _).measure_lt_top.ne) hm.ne')).ne

end MeasureTheory.HasChartBounds
