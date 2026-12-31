/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Comparison of metric derivatives

If the distances of the points of a curve to its point at time `t` are asymptotically at most those
of a second curve, then so is the metric derivative at `t`. The bound is required up to every factor
`r > 1`, as given for example by charts that are close to isometries near their centre.

## Main results

* `TauCeti.metricDerivative_le_of_forall_one_lt`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- Let `γ` and `δ` be curves in possibly different spaces. If, for every `r > 1`, the distance of
`γ u` to `γ t` is at most `r` times the distance of `δ u` to `δ t` for all `u` near `t`, then the
metric derivative of `γ` at `t` is at most that of `δ`. -/
theorem metricDerivative_le_of_forall_one_lt {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {γ : ℝ → X} {δ : ℝ → Y} {t : ℝ}
    (h : ∀ r : ℝ≥0, 1 < r → ∀ᶠ u in 𝓝 t, edist (γ u) (γ t) ≤ r * edist (δ u) (δ t)) :
    metricDerivative γ t ≤ metricDerivative δ t := by
  have hle : ∀ r : ℝ≥0, 1 < r → metricDerivative γ t ≤ r * metricDerivative δ t := fun r hr ↦ by
    rw [metricDerivative_def, metricDerivative_def,
      ← ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
    refine limsup_le_limsup ?_
    filter_upwards [nhdsWithin_le_nhds (h r hr)] with u hu
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right hu _
  simpa using ENNReal.le_add_of_forall_one_lt_le_add_mul (b := 0) fun r hr ↦ by
    simpa using hle r hr

end TauCeti
