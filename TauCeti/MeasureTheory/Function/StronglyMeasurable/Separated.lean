/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Topology.MetricSpace.MetricSeparated

/-!
# Strongly measurable functions with separated values

An almost everywhere strongly measurable function takes its values, almost everywhere, in a
separable set (`MeasureTheory.AEStronglyMeasurable.isSeparable_ae_range`). If the values of the
function are moreover `ε`-separated for some `ε ≠ 0`, that separable set of values is countable
(`Metric.IsSeparated.countable_of_isSeparable`), so the function is almost everywhere countably
valued (`MeasureTheory.AEStronglyMeasurable.exists_countable_ae_mem_of_isSeparated`).

Consequently an injective function with `ε`-separated values is not almost everywhere strongly
measurable for a nonzero measure without atoms
(`MeasureTheory.not_aestronglyMeasurable_of_injective_of_isSeparated`). This is the usual
obstruction to strong measurability in a non-separable Banach space such as `ℓ^∞(ℕ)`, where
uncountable separated sets exist.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 1.1.
-/

public section

open Set Metric
open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] {μ : Measure α} [PseudoEMetricSpace β] {g : α → β}
  {ε : ℝ≥0∞}

/-- An almost everywhere strongly measurable function whose values are `ε`-separated, `ε ≠ 0`,
takes almost all its values in a countable set. -/
theorem AEStronglyMeasurable.exists_countable_ae_mem_of_isSeparated
    (hg : AEStronglyMeasurable g μ) (hs : IsSeparated ε (range g)) (hε : ε ≠ 0) :
    ∃ s : Set β, s.Countable ∧ ∀ᵐ x ∂μ, g x ∈ s := by
  obtain ⟨t, ht, hae⟩ := hg.isSeparable_ae_range
  refine ⟨range g ∩ t, (hs.subset inter_subset_left).countable_of_isSeparable hε
    (ht.mono inter_subset_right), ?_⟩
  filter_upwards [hae] with x hx using ⟨mem_range_self x, hx⟩

/-- An injective function with `ε`-separated values, `ε ≠ 0`, is not almost everywhere strongly
measurable for a nonzero measure that vanishes on singletons. -/
theorem not_aestronglyMeasurable_of_injective_of_isSeparated [NullSingletonClass μ] [NeZero μ]
    (hinj : Function.Injective g) (hs : IsSeparated ε (range g)) (hε : ε ≠ 0) :
    ¬AEStronglyMeasurable g μ := by
  intro hg
  obtain ⟨s, hsc, hae⟩ := hg.exists_countable_ae_mem_of_isSeparated hs hε
  have hnull : ∀ᵐ x ∂μ, x ∉ g ⁻¹' s :=
    measure_eq_zero_iff_ae_notMem.1 ((hsc.preimage hinj).measure_zero μ)
  obtain ⟨x, hx, hx'⟩ := (hae.and hnull).exists
  exact hx' hx

end MeasureTheory
