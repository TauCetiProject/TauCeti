/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Topology.Algebra.Order.Field

/-!
# Small-ball volume ratios

If the ratio of ball measure to radius raised to a power tends to a limit at a fixed center,
multiplying the ball radius by a positive factor multiplies the limit by that factor to the same
power.
-/

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- Rescaling the radius by `c` rescales the small-ball volume ratio limit by `c ^ n`. -/
public theorem tendsto_measure_ball_mul_div_pow {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X]
    (μ : Measure X) (p : X) (n : ℕ) {ω : ℝ≥0∞}
    (hω : Tendsto (fun r : ℝ ↦ μ (ball p r) / ENNReal.ofReal r ^ n) (𝓝[>] 0) (𝓝 ω))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ μ (ball p (r * c)) / ENNReal.ofReal r ^ n)
      (𝓝[>] 0) (𝓝 (ω * ENNReal.ofReal c ^ n)) := by
  have ht : Tendsto (fun r : ℝ ↦ r * c) (𝓝[>] 0) (𝓝[>] 0) :=
    (TauCeti.tendsto_const_mul_nhdsGT_zero hc).congr fun r ↦ mul_comm c r
  have hfin : ENNReal.ofReal c ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.Tendsto.mul_const (hω.comp ht) (Or.inr hfin)).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  have hr0 : 0 < r := hr
  have hne : ENNReal.ofReal c ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hc).ne'
  simp only [Function.comp_apply, ENNReal.ofReal_mul hr0.le, mul_pow]
  rw [ENNReal.div_mul _ (Or.inr hne) (Or.inr hfin), mul_div_assoc,
    ENNReal.div_self hne hfin, mul_one]

end MeasureTheory.Measure
