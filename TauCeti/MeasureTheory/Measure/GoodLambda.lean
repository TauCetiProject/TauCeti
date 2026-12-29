/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Good-`λ` inequalities at the level zero

A good-`λ` inequality compares `μ {M > θ t, B ≤ δ t}` with `μ {M > t}` for two functions `M` and `B`
with values in `[0, ∞]`. Proofs often need a positive level `t`. This file shows that the inequality
then also holds at the level zero, by continuity of the measure from below. How these inequalities
integrate to bounds of moments is the subject of
`TauCeti.MeasureTheory.Integral.LayerCake.GoodLambda`.

## Main results

* `TauCeti.measure_mul_lt_and_le_le_of_forall_pos`: a good-`λ` inequality at all positive levels
  holds at the level zero.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- A good-`λ` inequality which holds at all positive levels holds at the level zero. The functions
need not be measurable, and the measure is arbitrary. -/
theorem TauCeti.measure_mul_lt_and_le_le_of_forall_pos {M B : α → ℝ≥0∞} {θ δ : ℝ≥0} {c : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, 0 < t →
      μ {x | (θ * t : ℝ≥0) < M x ∧ B x ≤ (δ * t : ℝ≥0)} ≤ c * μ {x | (t : ℝ≥0∞) < M x})
    (t : ℝ≥0) :
    μ {x | (θ * t : ℝ≥0) < M x ∧ B x ≤ (δ * t : ℝ≥0)} ≤ c * μ {x | (t : ℝ≥0∞) < M x} := by
  rcases eq_zero_or_pos t with rfl | ht
  swap
  · exact h t ht
  -- the event at the level zero is contained in the event at every small level
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ((θ * t : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ≥0 ↦ θ * t) (𝓝[>] 0) (𝓝 (θ * 0)) :=
      (tendsto_id.const_mul θ).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_coe.2 this
  refine measure_le_of_eventually_mem_of_frequently_measure_le (l := 𝓝[>] (0 : ℝ≥0))
    (G := fun t ↦ {x | (θ * t : ℝ≥0) < M x ∧ B x ≤ (δ * t : ℝ≥0)}) (.of_forall fun x hx ↦ ?_)
    (Eventually.frequently ?_)
  · simp only [mul_zero, ENNReal.coe_zero, mem_ofPred_eq] at hx
    filter_upwards [hlim.eventually_lt_const hx.1] with t ht using ⟨ht, hx.2.trans zero_le⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h t ht).trans (mul_le_mul_right (measure_mono fun x hx ↦
      (ENNReal.coe_le_coe.2 zero_le).trans_lt hx) _)
