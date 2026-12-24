/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Bounding the variation of a function by a lower integral

If the distance between the values of a function at `s ≤ u` is at most the lower integral of a
density over `(s, u]`, then its variation on `[a, b]` is at most the lower integral of this density
over `(a, b]` (`eVariationOn.le_lintegral_of_edist_le_lintegral`). The function is defined on any
linear order with closed order relation, and the measure and the density are arbitrary.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace eVariationOn

/-- If the distance between the values of `γ` at `s ≤ u` in `[a, b]` is at most the lower integral
of `m` over `(s, u]`, then the variation of `γ` on `[a, b]` is at most the lower integral of `m`
over `(a, b]`. -/
theorem le_lintegral_of_edist_le_lintegral {ι X : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] {γ : ι → X} {m : ι → ℝ≥0∞} {a b : ι} {μ : Measure ι}
    (h : ∀ ⦃s u⦄, a ≤ s → s ≤ u → u ≤ b → edist (γ s) (γ u) ≤ ∫⁻ t in Ioc s u, m t ∂μ) :
    eVariationOn γ (Icc a b) ≤ ∫⁻ t in Ioc a b, m t ∂μ := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, ∫⁻ t in Ioc (u i) (u (i + 1)), m t ∂μ :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [edist_comm]
          exact h (hus i).1 (hu i.le_succ) (hus (i + 1)).2
    _ = ∫⁻ t in Ioc (u 0) (u n), m t ∂μ := TauCeti.sum_setLIntegral_Ioc_adjacent_intervals hu n
    _ ≤ ∫⁻ t in Ioc a b, m t ∂μ := lintegral_mono_set (Ioc_subset_Ioc (hus 0).1 (hus n).2)

end eVariationOn
