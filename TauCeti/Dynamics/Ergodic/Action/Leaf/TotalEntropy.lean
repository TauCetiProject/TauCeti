/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Support
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.ConditionalLabel
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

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
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [ContinuousSMul V X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {μ : Measure X} [IsProbabilityMeasure μ] (A : ExpandingAction μ V)

variable {H : Type*} [Group H] [TopologicalSpace H] [MulAction H X] {W : Subgroup H}
  (hfree : ∀ᵐ x ∂μ, Function.Injective (fun w : W ↦ w • x))
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι) (ha : ∀ (v : V) (x : X), ι v • x = v • x)
  (η : SubordinatePartition H μ W Y)

include hi ha hfree in
/-- Suppose `μ` is invariant under `V`. If the larger group acts almost everywhere freely
and has an increasing subordinate partition, then the measure entropy of `A.T.symm`
is at least the logarithm of the Haar character of `A.D`. -/
theorem log_haarChar_le_measureEntropy_of_smulInvariantMeasure (hinc : η.Increasing A.T)
    (h : SMulInvariantMeasure V X μ) :
    ENNReal.ofReal (Real.log A.haarChar.toReal) ≤ TauCeti.measureEntropy μ A.T.symm := by
  have := polishSpace_of_weaklyLocallyCompactSpace X
  obtain ⟨ξ, hξ, -, -, -, hiff, -⟩ :=
    MonoidHom.contracting_leaf_support_reduction ι hi ha A η hfree hinc
  rw [← hiff.mpr h]
  exact conditionalLabelEntropy_le_measureEntropy A.T.symm A.preserving_symm ξ.measurable_label
    (SubordinatePartition.increasing_iff.mp hξ)

include hi ha hfree in
/-- Suppose the larger group acts almost everywhere freely and has an increasing
subordinate partition whose conditional entropy equals the measure entropy.
Under the orbit support condition, the logarithm of the Haar character of `A.D`
bounds the measure entropy from above. Equality holds exactly for `V`-invariant measures. -/
theorem measureEntropy_le_log_haarChar_and_eq_iff_of_support (hinc : η.Increasing A.T)
    (hfull : conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) (h : ∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) :
    TauCeti.measureEntropy μ A.T.symm ≤ ENNReal.ofReal (Real.log A.haarChar.toReal) ∧
    (TauCeti.measureEntropy μ A.T.symm = ENNReal.ofReal (Real.log A.haarChar.toReal) ↔
      SMulInvariantMeasure V X μ) := by
  rw [← hfull]
  obtain ⟨ξ, -, -, -, hle, he, heq⟩ :=
    MonoidHom.contracting_leaf_support_reduction ι hi ha A η hfree hinc
  rw [heq s hs h]
  exact ⟨hle, he⟩

end TauCeti
