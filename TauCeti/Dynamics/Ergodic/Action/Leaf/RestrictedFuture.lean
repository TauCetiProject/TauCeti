/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.GeneratorRate
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Restriction
import TauCeti.Dynamics.Ergodic.MeasureEntropy.ConditionalLabel

/-!
# Removing exceptional points from future atoms

A measurable future atom may lie on one leaf only after removing a
null set. Restrict it to the actual orbit. This preserves the entropy
and the leaf interior, and makes the orbit containment exact.
-/

public section

open MeasureTheory MulAction Set
open scoped ENNReal Topology

namespace TauCeti

variable {X G Z : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G} [IsTopologicalGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X]
  [MeasurableSpace Z] [Nonempty Z] [Countable Z] [MeasurableSingletonClass Z]
  {μ : Measure X} [IsProbabilityMeasure μ] (A : ExpandingAction μ V) {b : X → Z}

/-- Suppose a countable label has finite entropy. Its future atoms are almost surely
bounded and contain an identity neighborhood along the leaf. If they determine the
orbit on a conull set, there is an increasing subordinate partition whose conditional
entropy is the total entropy. -/
theorem ExpandingAction.exists_subordinate_of_restricted_future (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞)
    (hk : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ leafSet V (futureLabel A.T.symm b) x ⊆ K)
    (hopen : ∀ᵐ x ∂μ, leafSet V (futureLabel A.T.symm b) x ∈ 𝓝 1)
    {u : Set X} (hu : ∀ᵐ x ∂μ, x ∈ u)
    (ho : ∀ x ∈ u, ∀ y ∈ u,
      futureLabel A.T.symm b y = futureLabel A.T.symm b x → y ∈ orbit V x) :
    ∃ η : SubordinatePartition G μ V ((ℕ → Z) × (ℕ → ℝ≥0∞)), η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  let a := futureLabel A.T.symm b
  have ha : Measurable a := measurable_futureLabel A.T.symm.measurable hb
  have := A.isMulRightInvariant Measure.haar
  obtain ⟨η, he⟩ := Measure.exists_subordinate_inter_orbit Measure.haar ha hk hopen
  refine ⟨η, A.increasing_inter_orbit ?_ he, ?_⟩
  · exact Filter.Eventually.of_forall fun x ↦
      (preimage_futureLabel_comp_symm_singleton A.T.symm b x).trans_subset inter_subset_right
  rw [A.measureEntropy_eq_partitionEntropyRate_of_mem_orbit hb hfin hu ho,
    partitionEntropyRate_eq_conditionalLabelEntropy_futureLabel_comp_symm
      A.T.symm A.preserving_symm hb hfin]
  exact (A.conditionalLabelEntropy_eq_inter_orbit ha he hu ho).symm

end TauCeti
