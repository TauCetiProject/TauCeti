/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Measurable selections of random closed sets

Let `Z : Ω → Closeds X` be a random closed set, a map measurable for the Fell σ-algebra
`TauCeti.fellMeasurableSpace` (used here as a local instance), in a locally compact,
second-countable Hausdorff space `X`. Such a space is Polish, and the Fell σ-algebra is generated
by the events of hitting open sets, so the measurable selection theorems for weakly measurable
closed-valued maps, `TauCeti.exists_measurable_forall_mem_of_nonempty` and
`TauCeti.exists_measurable_closure_range_eq`, apply to `Z`:

* there is a measurable map `ξ` with `ξ ω ∈ Z ω` whenever `Z ω` is nonempty
  (`TauCeti.RandomClosedSet.exists_measurable_mem_of_nonempty`);
* there is a *Castaing representation*: a sequence of measurable maps `ξ n` whose values are dense
  in `Z ω` whenever `Z ω` is nonempty
  (`TauCeti.RandomClosedSet.exists_measurable_closure_range_eq`).

Integrable selections, and the selection expectation built from them, are treated in
`TauCeti.Probability.RandomClosedSet.Selection.Expectation`.

## Main results

* `TauCeti.RandomClosedSet.exists_measurable_mem_of_nonempty`: measurable selections.
* `TauCeti.RandomClosedSet.exists_measurable_closure_range_eq`: the Castaing representation.

## References

* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, Probability Theory and Stochastic
  Modelling 87, 2017, Theorem 1.4.1, p. 77.
* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics 580, Springer, 1977, Chapter III.
-/

public section

open Set TopologicalSpace

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {Z : Ω → Closeds X}

/-- **Measurable selections of random closed sets.** In a nonempty, locally compact,
second-countable Hausdorff space, a random closed set `Z` has a measurable selection `ξ`:
`ξ ω ∈ Z ω` whenever `Z ω` is nonempty. -/
theorem exists_measurable_mem_of_nonempty [Nonempty X] (hZ : Measurable Z) :
    ∃ ξ : Ω → X, Measurable ξ ∧ ∀ ω, (Z ω : Set X).Nonempty → ξ ω ∈ Z ω :=
  have := polishSpace_of_weaklyLocallyCompactSpace X
  exists_measurable_forall_mem_of_nonempty (fun ω ↦ (Z ω).isClosed)
    fun _ hU ↦ hZ (measurableSet_fell_setOf_inter_nonempty hU)

/-- **Castaing representation of a random closed set.** In a nonempty, locally compact,
second-countable Hausdorff space, a random closed set `Z` is the closure of the values of a
sequence of measurable maps: `Z ω = cl {ξ n ω | n}` whenever `Z ω` is nonempty. -/
theorem exists_measurable_closure_range_eq [Nonempty X] (hZ : Measurable Z) :
    ∃ ξ : ℕ → Ω → X, (∀ n, Measurable (ξ n)) ∧
      ∀ ω, (Z ω : Set X).Nonempty → closure (range fun n ↦ ξ n ω) = Z ω :=
  have := polishSpace_of_weaklyLocallyCompactSpace X
  TauCeti.exists_measurable_closure_range_eq (fun ω ↦ (Z ω).isClosed)
    fun _ hU ↦ hZ (measurableSet_fell_setOf_inter_nonempty hU)

end TauCeti.RandomClosedSet
