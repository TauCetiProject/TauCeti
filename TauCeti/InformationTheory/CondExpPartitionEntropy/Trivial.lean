/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Conditional entropy given a trivial σ-algebra

Conditioning on a σ-algebra all of whose sets are null or conull does not change the entropy of a
countable partition: `H(P | m) = H(P)`. This extends
`TauCeti.condExpCountablePartitionEntropy_bot` from the smallest σ-algebra to those that are
trivial modulo null sets, such as the tail σ-algebra of a K-system.
-/

public section

open MeasureTheory Real

namespace TauCeti

variable {X ι : Type*} {m mX : MeasurableSpace X} {μ : Measure X}

/-- **Conditioning on a trivial σ-algebra.** If every set of the sub-σ-algebra `m` has measure
`0` or `1`, then `H(P | m) = H(P)` for every countable partition with null-measurable atoms. -/
theorem condExpCountablePartitionEntropy_of_forall_zero_or_one [Countable ι]
    (hm : m ≤ mX) (htriv : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ s = 1)
    {a : X → ι} (ha : ∀ i, NullMeasurableSet (a ⁻¹' {i}) μ) :
    condExpCountablePartitionEntropy μ m a = countablePartitionEntropy μ a := by
  have : IsZeroOrProbabilityMeasure μ := ⟨htriv Set.univ MeasurableSet.univ⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [condExpCountablePartitionEntropy_def, countablePartitionEntropy_def]
  rw [condExpCountablePartitionEntropy_congr (p := fun i _ ↦ μ.real (a ⁻¹' {i})),
    countablePartitionEntropy_def]
  · simp
  · intro i
    rw [condAtomProb_def]
    filter_upwards [MeasureTheory.condExp_ae_eq_integral_of_forall_zero_or_one hm htriv
      ((a ⁻¹' {i}).indicator (1 : X → ℝ))] with x hx
    rw [hx, integral_indicator₀ (ha i)]
    simp

end TauCeti
