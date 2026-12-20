/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Restriction
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Equality

/-!
# Entropy on a smaller contracting leaf

Compare the entropy on a larger leaf with the Haar factor on a smaller
one. Under the orbit support condition, the upper bound is sharp exactly
for invariant measures. Without that condition, invariance still gives
a lower bound. See Margulis and Tomanov (1994), §9, Theorem 9.7.
-/

public section

open MeasureTheory MulAction Set
open scoped ENNReal

namespace TauCeti

/-- An embedding compatible with two actions transfers discreteness of stabilizers. -/
theorem _root_.Topology.IsEmbedding.discreteTopology_stabilizer
    {X V W : Type*} [Group V] [Group W] [TopologicalSpace V] [TopologicalSpace W]
    [MulAction V X] [MulAction W X] {ι : V → W} (hi : Topology.IsEmbedding ι)
    (ha : ∀ (v : V) (x : X), ι v • x = v • x) (x : X)
    [DiscreteTopology (stabilizer W x)] :
    DiscreteTopology (stabilizer V x) := by
  have he := hi.comp
    (Topology.IsEmbedding.subtypeVal (p := fun v ↦ v ∈ stabilizer V x))
  apply (he.codRestrict (stabilizer W x) ?_).discreteTopology
  intro v
  change ι v • x = x
  rw [ha]
  exact v.property

variable {X G H Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [Group H] [TopologicalSpace H] [MulAction H X] {W : Subgroup H}
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι)
  (ha : ∀ (v : V) (x : X), ι v • x = v • x)
  [∀ x : X, DiscreteTopology (stabilizer W x)]

variable [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X]
  [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [ContinuousSMul V X]
  [T2Space W] [LocallyCompactSpace W] [SecondCountableTopology W] [ContinuousSMul W X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  (B : ExpandingAction μ W) (A : ExpandingAction μ V) (η : SubordinatePartition H μ W Y)

include hi ha B in
/-- An increasing partition on the larger group restricts to an increasing
partition on the smaller group. Its entropy bounds the entropy on the
smaller leaves and agrees with it under the orbit support condition. -/
theorem contracting_leaf_support_reduction [Nonempty Y] (hinc : η.Increasing A.T) :
    ∃ ξ : SubordinatePartition G μ V (Y × (ℕ → ℝ≥0∞)),
      ξ.Increasing A.T ∧
      (∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x) ∧
      conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
        conditionalLabelEntropy μ (η.label ∘ A.T) η.label ∧
      (conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
        ENNReal.ofReal (Real.log A.factor.toReal)) ∧
      (conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label =
        ENNReal.ofReal (Real.log A.factor.toReal) ↔ SMulInvariantMeasure V X μ) ∧
      (∀ s : Set X, (∀ᵐ x ∂μ, x ∈ s) →
        (∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) →
        conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
          conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label) := by
  have := A.right_invariant Measure.haar
  have (x : X) := hi.isEmbedding.discreteTopology_stabilizer ha x
  obtain ⟨ξ, he⟩ := exists_subordinate_inter_orbit ι hi ha Measure.haar η B.ae_free
  have hξ := increasing_inter_orbit A hinc he
  obtain ⟨hle, -, hiff⟩ := leaf_entropy_bound_and_equality A Measure.haar ξ hξ
  exact ⟨ξ, hξ, he, conditionalLabelEntropy_le_inter_orbit A he, hle, hiff,
    fun _ ↦ conditionalLabelEntropy_eq_of_support A he⟩

end TauCeti
