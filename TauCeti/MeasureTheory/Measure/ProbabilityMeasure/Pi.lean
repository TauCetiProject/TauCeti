/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Weak convergence of finite products of probability measures

Mathlib's `MeasureTheory.ProbabilityMeasure.continuous_pi` says that a finite product of probability
measures depends continuously on its factors. This file states the consequence for convergence along
a filter.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.tendsto_pi`: if every factor converges weakly, so does the
  product.
-/

public section

open Filter TopologicalSpace
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- If the factors `μs n i` converge weakly to `μ i` for every `i` in a finite index type, then the
product measures converge weakly to the product of the limits. -/
theorem tendsto_pi {ι κ : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, PseudoMetrizableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)] {l : Filter κ}
    {μs : κ → ∀ i, ProbabilityMeasure (α i)} {μ : ∀ i, ProbabilityMeasure (α i)}
    (h : ∀ i, Tendsto (fun n ↦ μs n i) l (𝓝 (μ i))) :
    Tendsto (fun n ↦ ProbabilityMeasure.pi (μs n)) l (𝓝 (ProbabilityMeasure.pi μ)) :=
  (continuous_pi.tendsto μ).comp (tendsto_pi_nhds.2 h)

end MeasureTheory.ProbabilityMeasure
