/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Joining
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Action
public import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# The set of joinings of continuous actions

Let `M` act on measurable spaces `X` and `Y`, and let `μ`, `ν` be measures on them. This file
studies the set of all joinings of `μ` and `ν` for the two actions (`TauCeti.IsJoiningSMul`).

The joinings form a convex subset of `Measure (X × Y)` over `ℝ≥0∞`, with no topological
hypotheses. For continuous actions on Borel pseudometrizable spaces, one of them second-countable,
the joinings form a closed subset of `ProbabilityMeasure (X × Y)` with its topology of
convergence in distribution (the weak topology): the intersection of the closed set of couplings
(`TauCeti.isClosed_setOfPred_isCoupling`) with the closed set of invariant probability measures
(`MeasureTheory.ProbabilityMeasure.isClosed_setOf_smulInvariantMeasure`). On compact metrizable
spaces they therefore form a compact set, and when `μ` and `ν` are invariant probability measures
this set is nonempty: it contains the product joining.

## Main results

* `TauCeti.convex_setOf_isJoiningSMul`: the joinings of `μ` and `ν` form a convex set.
* `TauCeti.isClosed_setOf_isJoiningSMul`: for continuous actions on pseudometrizable spaces, one
  of them second-countable, the joinings form a closed set of probability measures.
* `TauCeti.isCompact_setOf_isJoiningSMul`: on compact metrizable spaces they form a compact set.
* `TauCeti.nonempty_setOf_isJoiningSMul`: if `μ` and `ν` are invariant probability measures, the
  set of joinings is nonempty.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {M X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

variable (M μ ν)

/-- **Convexity.** The joinings of `μ` and `ν` form a convex subset of `Measure (X × Y)` over
`ℝ≥0∞`. -/
@[to_additive /-- **Convexity.** The joinings of `μ` and `ν` for additive actions form a convex
subset of `Measure (X × Y)` over `ℝ≥0∞`. -/]
theorem convex_setOf_isJoiningSMul [SMul M X] [SMul M Y] :
    Convex ℝ≥0∞ {ξ : Measure (X × Y) | IsJoiningSMul M μ ν ξ} := by
  rintro ξ ⟨hξ, hξi⟩ ξ' ⟨hξ', hξ'i⟩ a b - - hab
  refine ⟨?_, inferInstance⟩
  have h := (hξ.smul a).add (hξ'.smul b)
  rwa [← add_smul, ← add_smul, hab, one_smul, one_smul] at h

variable {M μ ν}

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.PseudoMetrizableSpace Y]

variable (M μ ν)

/-- **Closedness.** For continuous actions on Borel pseudometrizable spaces, one of them
second-countable, the joinings of `μ` and `ν` form a closed subset of
`ProbabilityMeasure (X × Y)` in the topology of convergence in distribution. -/
@[to_additive /-- **Closedness.** For continuous additive actions on Borel pseudometrizable
spaces, one of them second-countable, the joinings of `μ` and `ν` form a
closed subset of `ProbabilityMeasure (X × Y)` in the topology of convergence in distribution. -/]
theorem isClosed_setOf_isJoiningSMul [SecondCountableTopologyEither X Y] [SMul M X] [SMul M Y]
    [ContinuousConstSMul M X] [ContinuousConstSMul M Y] :
    IsClosed {ξ : ProbabilityMeasure (X × Y) | IsJoiningSMul M μ ν ξ} := by
  by_cases hμν : IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν
  · obtain ⟨_, _⟩ := hμν
    have h := (isClosed_setOfPred_isCoupling μ.toProbabilityMeasure ν.toProbabilityMeasure).inter
      (ProbabilityMeasure.isClosed_setOf_smulInvariantMeasure (M := M))
    simp only [← ofPred_and, Measure.coe_toProbabilityMeasure] at h
    convert h using 3 with ξ
    exact ⟨fun hξ ↦ ⟨hξ.isCoupling, hξ.smulInvariantMeasure⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
  · have h : {ξ : ProbabilityMeasure (X × Y) | IsJoiningSMul M μ ν ξ} = ∅ :=
      eq_empty_of_forall_notMem fun ξ (hξ : IsJoiningSMul M μ ν ξ) ↦ hμν <| by
        rw [← hξ.isCoupling.fst_eq, ← hξ.isCoupling.snd_eq]
        exact ⟨inferInstance, inferInstance⟩
    rw [h]
    exact isClosed_empty

/-- **Compactness.** For continuous actions on compact metrizable spaces, the joinings of `μ` and
`ν` form a compact subset of `ProbabilityMeasure (X × Y)` in the
topology of convergence in distribution. -/
@[to_additive /-- **Compactness.** For continuous additive actions on compact metrizable spaces,
the joinings of `μ` and `ν` form a compact subset of `ProbabilityMeasure (X × Y)` in the
topology of convergence in distribution. -/]
theorem isCompact_setOf_isJoiningSMul [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [SMul M X] [SMul M Y] [ContinuousConstSMul M X] [ContinuousConstSMul M Y] :
    IsCompact {ξ : ProbabilityMeasure (X × Y) | IsJoiningSMul M μ ν ξ} :=
  (isClosed_setOf_isJoiningSMul M μ ν).isCompact

end Topology

variable (M μ ν)

/-- **Nonemptiness.** If the probability measures `μ` and `ν` are invariant, the set of joinings
of `μ` and `ν` is nonempty. The product joining `μ.prod ν` is a joining by
`TauCeti.IsJoiningSMul.prod`. -/
@[to_additive /-- **Nonemptiness.** If the probability measures `μ` and `ν` are invariant under
the additive actions, the set of joinings of `μ` and `ν` is nonempty. The product joining
`μ.prod ν` is a joining by `TauCeti.IsJoiningVAdd.prod`. -/]
theorem nonempty_setOf_isJoiningSMul [SMul M X] [SMul M Y] [MeasurableConstSMul M X]
    [MeasurableConstSMul M Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure M X μ] [SMulInvariantMeasure M Y ν] :
    {ξ : ProbabilityMeasure (X × Y) | IsJoiningSMul M μ ν ξ}.Nonempty :=
  ⟨⟨μ.prod ν, inferInstance⟩, IsJoiningSMul.prod⟩

end TauCeti
