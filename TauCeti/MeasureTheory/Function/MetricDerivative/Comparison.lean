/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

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
  have hlim : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) * metricDerivative δ t) (𝓝[>] 1)
      (𝓝 (metricDerivative δ t)) := by
    have := ENNReal.Tendsto.mul_const (b := metricDerivative δ t)
      ((ENNReal.continuous_coe.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
      (Or.inl (by simp))
    simpa using this
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hle)

end TauCeti
