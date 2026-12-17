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

The two patch estimates give bounds independent of the shape of the patch.
If a chart has positive mass and the measure is finite, the chart covolume
is finite and strictly positive. The proof does not require a smooth density.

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

include h hi hμ

include hm in
/-- Each compact neighborhood inside the chart has positive mass. -/
theorem measure_image_pos_of_mem_nhds {s : Set (Fin k → ℝ)}
    (hs : s ⊆ closedBall 0 r) (hc : IsCompact s) (hn : s ∈ 𝓝 0) :
    0 < μ ((fun z ↦ f z • y) '' s) := by
  by_contra! he
  have hp := (ENNReal.mul_pos (volume.measure_pos_of_mem_nhds hn).ne' hm.ne').trans_le
    (h.volume_mul_measure_image_closedBall_le hμ hi hc.measurableSet hs)
  rw [nonpos_iff_eq_zero.mp he, zero_mul, mul_zero] at hp
  exact lt_irrefl _ hp

/-- A lower bound in terms of the mass of the larger chart. -/
theorem le_chartCovolume :
    volume (closedBall (0 : Fin k → ℝ) r) /
      ((K : ℝ≥0∞) ^ k * μ ((fun z ↦ f z • y) '' closedBall 0 (K * r))) ≤
    volume.chartCovolume μ (fun z ↦ f z • y) 0 := by
  have hK : (0 : ℝ≥0∞) < K := by exact_mod_cast zero_lt_one.trans_le h.one_le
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
  rw [ENNReal.le_div_iff_mul_le (.inl hz) (.inl (ne_top_of_le_ne_top ht hd)),
    mul_comm (_ / _), ← mul_div_assoc,
    ENNReal.div_le_iff_le_mul (.inl (mul_ne_zero (pow_ne_zero _ hK.ne') hp.ne'))
      (.inl (ENNReal.mul_ne_top (by finiteness) ht))]
  rw [mul_left_comm (volume s), ← mul_assoc]
  exact h.measure_image_mul_volume_closedBall_le hμ hi hc.measurableSet hs

/-- An upper bound in terms of the mass of the original chart. -/
theorem chartCovolume_le :
    volume.chartCovolume μ (fun z ↦ f z • y) 0 ≤
      (K : ℝ≥0∞) ^ k * volume (closedBall (0 : Fin k → ℝ) (K * r)) /
        μ ((fun z ↦ f z • y) '' closedBall 0 r) := by
  have hK : (0 : ℝ≥0∞) < K := by exact_mod_cast zero_lt_one.trans_le h.one_le
  have hD : 0 < volume (closedBall (0 : Fin k → ℝ) (K * r)) :=
    volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _
      (mul_pos (by exact_mod_cast zero_lt_one.trans_le h.one_le) h.pos))
  by_cases hz : μ ((fun z ↦ f z • y) '' closedBall 0 r) = 0
  · rw [hz, ENNReal.div_zero (mul_ne_zero (pow_ne_zero _ hK.ne') hD.ne')]
    exact le_top
  refine limsup_le_of_le (by isBoundedDefault) ?_
  refine eventually_shrinkingCompactNhds.mpr
    ⟨closedBall 0 r, closedBall_mem_nhds _ h.pos, fun s hs hc hn ↦ ?_⟩
  have hp := h.measure_image_pos_of_mem_nhds hμ hi (pos_iff_ne_zero.mpr hz) hs hc hn
  by_cases ht : μ ((fun z ↦ f z • y) '' s) = ∞
  · rw [ht, ENNReal.div_top]
    exact bot_le
  have hfin : μ ((fun z ↦ f z • y) '' closedBall 0 r) ≠ ∞ := by
    intro he
    have hb := h.volume_mul_measure_image_closedBall_le hμ hi hc.measurableSet hs
    rw [he, ENNReal.mul_top (volume.measure_pos_of_mem_nhds hn).ne'] at hb
    exact ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top ht (isCompact_closedBall _ _).measure_lt_top.ne) (top_unique hb)
  rw [ENNReal.div_le_iff_le_mul (.inl hp.ne') (.inl ht),
    mul_comm (_ / _), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (.inl hz) (.inl hfin),
    mul_left_comm]
  exact h.volume_mul_measure_image_closedBall_le hμ hi hc.measurableSet hs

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
