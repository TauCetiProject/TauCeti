/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Tails of a finite Lebesgue integral

The intervals `[t, ∞)` decrease to the empty set as `t → ∞`, so the integrals over them of a
function `f : α → ℝ≥0∞` of finite integral tend to `0`.

## Main statements

* `TauCeti.tendsto_setLIntegral_Ici_atTop`: `∫⁻_{[t, ∞)} f → 0` as `t → ∞` when `∫⁻ f` is finite.
-/

public section

namespace TauCeti

open MeasureTheory Filter Topology
open scoped ENNReal

/-- **Tails of a finite integral.** If the integral of `f` is finite, then its integrals over the
intervals `[t, ∞)` tend to `0` as `t → ∞`. No measurability of `f` is assumed. -/
theorem tendsto_setLIntegral_Ici_atTop {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIciTopology α] [NoMaxOrder α] [(atTop : Filter α).IsCountablyGenerated]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (h : ∫⁻ x, f x ∂μ ≠ ∞) : Tendsto (fun t ↦ ∫⁻ x in Set.Ici t, f x ∂μ) atTop (𝓝 0) := by
  refine .of_neBot_imp fun hne ↦ ?_
  have := (atTop_neBot_iff.1 hne).1
  have := isFiniteMeasure_withDensity h
  have hI := tendsto_measure_iInter_atTop (μ := μ.withDensity f) (s := Set.Ici)
    (fun _ ↦ measurableSet_Ici.nullMeasurableSet) antitone_Ici ⟨Classical.arbitrary α,
      measure_ne_top _ _⟩
  have hempty : ⋂ t : α, Set.Ici t = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    let ⟨y, hy⟩ := exists_gt x
    hy.not_ge (Set.mem_iInter.1 hx y)
  rw [hempty, measure_empty] at hI
  exact hI.congr fun t ↦ withDensity_apply _ measurableSet_Ici

end TauCeti
