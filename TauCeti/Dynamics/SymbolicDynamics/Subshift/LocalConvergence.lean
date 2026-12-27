/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Subshift
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Compactness

/-!
# Local compactness criteria on the full shift

The compactness theorems for the topology of local convergence are stated for probability
measures on the set `univ` of all configurations. Here they are restated for probability measures
on the full shift `(⊤ : Subshift Γ I E)`, the configuration space of Gibbs measures.

## Main results

* `TauCeti.Subshift.exists_tendsto_localConvergence_of_eventually_map_restrict_le`: a family of
  probability measures on the full shift whose finite marginals are eventually dominated by
  finite measures has a local limit along an ultrafilter.
* `TauCeti.Subshift.isCompact_localConvergence_setOf_map_restrict_le`: the probability measures on
  the full shift whose finite marginals are dominated by given finite measures form a compact set
  for local convergence.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Proposition (4.9) and Theorem (4.22).
-/

open Filter MeasureTheory Set

namespace TauCeti.Subshift

variable {Γ I E : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace E] [MeasurableSpace E]
  [StandardBorelSpace E]

/-- Probability measures on the full shift have a local limit along an ultrafilter if each finite
marginal is eventually dominated by a finite measure. Every marginal of the limit obeys its
corresponding bound. -/
public theorem exists_tendsto_localConvergence_of_eventually_map_restrict_le {κ : Type*}
    (u : Ultrafilter κ) (μ : κ → ProbabilityMeasure (⊤ : Subshift Γ I E))
    (ν : ∀ D : Finset I, Measure (D → E)) [∀ D, IsFiniteMeasure (ν D)]
    (hμ : ∀ D : Finset I, ∀ᶠ k in (u : Filter κ),
      (μ k).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) :
    ∃ η : ProbabilityMeasure (⊤ : Subshift Γ I E),
      (∀ D : Finset I, η.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) ∧
      Tendsto μ (u : Filter κ)
        (@nhds _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E))) η) := by
  -- The types depend on the set of configurations, so `Subshift.coe_top` cannot be rewritten in
  -- place: generalize that set to a variable `S` with `S = univ` and substitute.
  have key (S : Set (I → E)) (hS : S = univ) (μ : κ → ProbabilityMeasure S)
      (hμ : ∀ D : Finset I, ∀ᶠ k in (u : Filter κ),
        (μ k).toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) :
      ∃ η : ProbabilityMeasure S,
        (∀ D : Finset I, η.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D) ∧
        Tendsto μ (u : Filter κ) (@nhds _ (localConvergence S) η) := by
    subst hS
    exact TauCeti.exists_tendsto_localConvergence_of_eventually_map_restrict_le u μ ν hμ
  exact key _ coe_top μ hμ

/-- The probability measures on the full shift whose finite-dimensional marginals are bounded by
prescribed finite measures form a compact set for local convergence. -/
public theorem isCompact_localConvergence_setOf_map_restrict_le
    (ν : ∀ D : Finset I, Measure (D → E)) [∀ D, IsFiniteMeasure (ν D)] :
    @IsCompact _ (localConvergence ((⊤ : Subshift Γ I E) : Set (I → E)))
      {μ : ProbabilityMeasure (⊤ : Subshift Γ I E) |
        ∀ D : Finset I, μ.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D} := by
  -- As above, `Subshift.coe_top` is used by substituting a variable set of configurations.
  have key (S : Set (I → E)) (hS : S = univ) :
      @IsCompact _ (localConvergence S) {μ : ProbabilityMeasure S |
        ∀ D : Finset I, μ.toMeasure.map (D.restrict (π := fun _ ↦ E) ∘ Subtype.val) ≤ ν D} := by
    subst hS
    exact TauCeti.isCompact_localConvergence_setOf_map_restrict_le ν
  exact key _ coe_top

end TauCeti.Subshift
