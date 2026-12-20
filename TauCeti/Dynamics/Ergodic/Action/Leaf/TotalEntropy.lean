/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Support
public import TauCeti.Dynamics.Ergodic.Action.Leaf.GeneratorRate

/-!
# Total entropy and orbit support

On a group of contracting leaves, invariance gives the lower entropy
bound. If a larger group has a subordinate partition of full entropy,
an orbit support condition gives the reverse bound and its equality case.
-/

public section

open MeasureTheory MulAction Set
open scoped ENNReal

namespace TauCeti

variable {X G Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [ContinuousSMul V X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V)

/-- If the smaller contracting group preserves the probability, the log
Haar factor is a lower bound. This does not require an orbit support condition. -/
theorem log_factor_le_measureEntropy_of_invariant
    [∀ x : X, DiscreteTopology (stabilizer V x)]
    (ξ : SubordinatePartition G μ V Y) (hinc : ξ.Increasing A.T) (hi : SMulInvariantMeasure V X μ) :
    ENNReal.ofReal (Real.log A.factor.toReal) ≤ TauCeti.measureEntropy μ A.T.symm := by
  rw [← (leaf_entropy_bound_and_equality A Measure.haar ξ hinc).2.2.mpr hi]
  exact conditionalLabelEntropy_le_measureEntropy A.T.symm A.preserving_symm ξ.measurable_label
    (SubordinatePartition.increasing_iff.mp hinc)

variable {H : Type*} [Group H] [TopologicalSpace H] [MulAction H X] {W : Subgroup H}
  [T2Space W] [LocallyCompactSpace W]
  [SecondCountableTopology W] [ContinuousSMul W X]
  [∀ x : X, DiscreteTopology (stabilizer W x)]
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι)
  (ha : ∀ (v : V) (x : X), ι v • x = v • x)
  (B : ExpandingAction μ W) (η : SubordinatePartition H μ W Y)

include hi ha in
/-- A larger increasing partition suffices for the lower bound. -/
theorem log_factor_le_measureEntropy_of_embedding (hT : A.T = B.T) (hinc : η.Increasing B.T)
    (h : SMulInvariantMeasure V X μ) :
    ENNReal.ofReal (Real.log A.factor.toReal) ≤ TauCeti.measureEntropy μ B.T.symm := by
  rw [← hT] at hinc ⊢
  obtain ⟨ξ, hξ, -⟩ := contracting_leaf_support_reduction ι hi ha B A η hinc
  have (x : X) := hi.isEmbedding.discreteTopology_stabilizer ha x
  exact log_factor_le_measureEntropy_of_invariant A ξ hξ h

include hi ha in
/-- Under the support condition the entropy bound uses the smaller
group. Equality is equivalent to invariance under this group. -/
theorem measureEntropy_bound_and_equality_of_support (hT : A.T = B.T) (hinc : η.Increasing B.T)
    (hfull : conditionalLabelEntropy μ (η.label ∘ B.T) η.label = TauCeti.measureEntropy μ B.T.symm)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) :
    TauCeti.measureEntropy μ B.T.symm ≤ ENNReal.ofReal (Real.log A.factor.toReal) ∧
    (TauCeti.measureEntropy μ B.T.symm = ENNReal.ofReal (Real.log A.factor.toReal) ↔
      SMulInvariantMeasure V X μ) := by
  rw [← hfull, ← hT]
  rw [← hT] at hinc
  obtain ⟨ξ, -, -, -, hle, he, heq⟩ := contracting_leaf_support_reduction ι hi ha B A η hinc
  rw [heq s hs h]
  exact ⟨hle, he⟩

end TauCeti
