/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Restriction
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Equality
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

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

variable {X G H Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [Group H] [TopologicalSpace H] [MulAction H X] {W : Subgroup H}
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι) (ha : ∀ (v : V) (x : X), ι v • x = v • x)

variable [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  [IsTopologicalGroup V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [ContinuousSMul V X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V) (η : SubordinatePartition H μ W Y)

include hi ha in
/-- Suppose `W` acts almost everywhere freely. Restrict an increasing subordinate
partition to `V`. Almost every new atom is the intersection of the old atom with
the `V`-orbit. The new conditional entropy is at most the old one and at most the
logarithm of the Haar character of `A.D`. It attains the latter bound exactly for
`V`-invariant measures. Under the orbit support condition the two entropies agree. -/
theorem _root_.MonoidHom.contracting_leaf_support_reduction [Nonempty Y]
    (hfree : ∀ᵐ x ∂μ, Function.Injective (fun w : W ↦ w • x)) (hinc : η.Increasing A.T) :
    ∃ ξ : SubordinatePartition G μ V (Y × (ℕ → ℝ≥0∞)),
      ξ.Increasing A.T ∧
      (∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x) ∧
      conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
        conditionalLabelEntropy μ (η.label ∘ A.T) η.label ∧
      (conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
        ENNReal.ofReal (Real.log A.haarChar.toReal)) ∧
      (conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label =
        ENNReal.ofReal (Real.log A.haarChar.toReal) ↔ SMulInvariantMeasure V X μ) ∧
      (∀ s : Set X, (∀ᵐ x ∂μ, x ∈ s) →
        (∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) →
        conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
          conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label) := by
  have := polishSpace_of_weaklyLocallyCompactSpace X
  have := nonempty_of_isProbabilityMeasure μ
  have hf : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x) := by
    filter_upwards [hfree] with x hx
    simpa only [Function.comp_def, ha] using hx.comp hi.injective
  obtain ⟨ξ, he⟩ := MonoidHom.exists_subordinate_inter_orbit ι hi ha η hfree
  have hξ := A.increasing_inter_orbit (SubordinatePartition.increasing_iff.mp hinc) he
  obtain ⟨hle, -, hiff⟩ := leaf_entropy_bound_and_equality A Measure.haar ξ hf hξ
  have hrest := A.conditionalLabelEntropy_inter_orbit_le η.measurable_label ξ.measurable_label he
  exact ⟨ξ, hξ, he, hrest, hle, hiff,
    fun _ ↦ conditionalLabelEntropy_eq_of_support A ξ.measurable_label he⟩

end TauCeti
