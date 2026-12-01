/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Joining
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The set of joinings of continuous actions

Let `M` act on measurable spaces `X` and `Y`, and let `μ`, `ν` be measures on them. This file
studies the set of all joinings of `μ` and `ν` for the two actions (`TauCeti.IsJoiningSMul`).

The joinings form a convex subset of `Measure (X × Y)` over `ℝ≥0∞`, with no topological
hypotheses. For continuous actions on Borel pseudometrizable spaces, one of them second-countable,
the joinings form a closed subset of `ProbabilityMeasure (X × Y)` with its topology of
convergence in distribution (the weak topology). On compact metrizable spaces they therefore form
a compact set, and when `μ` and `ν` are invariant probability measures this set is nonempty: it
contains the product joining.

## Main results

* `TauCeti.convex_setOf_isJoiningSMul`: the joinings of `μ` and `ν` form a convex set.
* `TauCeti.isJoiningSMul_iff_map_eq`: for a probability measure on `X × Y`, being a joining is
  the condition that its marginals are `μ` and `ν` and that it is fixed by the push-forward along
  every `(m • ·)`.
* `TauCeti.isClosed_setOf_isJoiningSMul`: for continuous actions on pseudometrizable spaces, one
  of them second-countable, the joinings form a closed set of probability measures.
* `TauCeti.isCompact_setOf_isJoiningSMul`: on compact metrizable spaces they form a compact set.
* `TauCeti.nonempty_setOf_isJoiningSMul`: if `μ` and `ν` are invariant, the set of joinings
  contains the product joining.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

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

/-- For a probability measure `ξ` on `X × Y` and a measurable action, `ξ` is a joining of the
probability measures `μ` and `ν` exactly when its marginals are `μ` and `ν` and it is fixed by
the push-forward along each `(m • ·)`. -/
@[to_additive /-- For a probability measure `ξ` on `X × Y` and a measurable additive action, `ξ`
is a joining of the probability measures `μ` and `ν` exactly when its marginals are `μ` and `ν`
and it is fixed by the push-forward along each `(m +ᵥ ·)`. -/]
theorem isJoiningSMul_iff_map_eq [SMul M X] [SMul M Y] [MeasurableConstSMul M X]
    [MeasurableConstSMul M Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ξ : ProbabilityMeasure (X × Y)) :
    IsJoiningSMul M μ ν ξ ↔ ξ.map Prod.fst = μ.toProbabilityMeasure ∧
      ξ.map Prod.snd = ν.toProbabilityMeasure ∧ ∀ m : M, ξ.map (m • ·) = ξ := by
  simp_rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure, ← Measure.fst.eq_1, ← Measure.snd.eq_1]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hξ⟩
    exact ⟨h₁, h₂, fun m ↦ (measurePreserving_smul m _).map_eq⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨h₁, h₂⟩, ⟨fun m s hs ↦ ?_⟩⟩
    rw [← Measure.map_apply (measurable_const_smul m) hs, h₃ m]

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
    simp_rw [isJoiningSMul_iff_map_eq, ofPred_and, ofPred_forall]
    refine .inter (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst)
      continuous_const) (.inter (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd)
      continuous_const) (isClosed_iInter fun m ↦ ?_))
    exact isClosed_eq (ProbabilityMeasure.continuous_map (continuous_const_smul m)) continuous_id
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
of `μ` and `ν` contains the product joining `μ.prod ν`. -/
@[to_additive /-- **Nonemptiness.** If the probability measures `μ` and `ν` are invariant under
the additive actions, the set of joinings of `μ` and `ν` contains the product joining
`μ.prod ν`. -/]
theorem nonempty_setOf_isJoiningSMul [SMul M X] [SMul M Y] [MeasurableConstSMul M X]
    [MeasurableConstSMul M Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure M X μ] [SMulInvariantMeasure M Y ν] :
    {ξ : ProbabilityMeasure (X × Y) | IsJoiningSMul M μ ν ξ}.Nonempty :=
  ⟨⟨μ.prod ν, inferInstance⟩, IsJoiningSMul.prod⟩

end TauCeti
