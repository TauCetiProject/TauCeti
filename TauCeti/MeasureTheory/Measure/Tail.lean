/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Elementary tail bounds

## Main results

* `TauCeti.measureReal_le_abs_le_add`: the tail event of an absolute value is the union of the
  upper and lower tails, so its measure is at most the sum of their measures.
* `TauCeti.tendsto_measure_setOf_le_norm_atTop`: the norm tails `{z | r ≤ ‖z‖}` of a finite
  measure on a seminormed group tend to zero as `r → ∞`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The measure of the event `ε ≤ |f|` is at most the sum of the measures of the upper tail
`ε ≤ f` and the lower tail `ε ≤ -f`. -/
theorem measureReal_le_abs_le_add {f : Ω → ℝ} {ε : ℝ} :
    μ.real {ω | ε ≤ |f ω|} ≤
      μ.real {ω | ε ≤ f ω} + μ.real {ω | ε ≤ -f ω} := by
  have hset : {ω | ε ≤ |f ω|} = {ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_abs'.1 h with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl h'
    · rintro (h | h)
      · exact le_abs'.2 (Or.inr h)
      · exact le_abs'.2 (Or.inl (by linarith))
  rw [hset]
  exact measureReal_union_le _ _

/-- The norm tails `{z | r ≤ ‖z‖}` of a finite measure on a seminormed group tend to zero as
`r → ∞`: they decrease to the empty set. No tightness of the measure is needed, and unlike
`MeasureTheory.tendsto_measure_dist_ge_atTop` applied to the identity, no strong measurability
either, so this applies on non-separable spaces such as `ℓ^∞(T)`. -/
theorem tendsto_measure_setOf_le_norm_atTop {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (L : Measure E) [IsFiniteMeasure L] :
    Tendsto (fun r : ℝ ↦ L {z | r ≤ ‖z‖}) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := L) (s := fun r : ℝ ↦ {z : E | r ≤ ‖z‖})
    (fun r ↦ (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet)
    (fun r r' hrr' z (hz : r' ≤ ‖z‖) ↦ hrr'.trans hz) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ r : ℝ, {z : E | r ≤ ‖z‖}) = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz ↦ by
      have h : ‖z‖ + 1 ≤ ‖z‖ := Set.mem_iInter.1 hz (‖z‖ + 1)
      exact h.not_gt (lt_add_one _)
  simpa only [hempty, measure_empty, Function.comp_def] using hlim

end TauCeti
