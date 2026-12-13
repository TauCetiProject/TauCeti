/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Entropy of `N`-bit labels

Specializes the finite-alphabet partition-entropy bounds to binary registers `Fin N → Bool`:
- `TauCeti.countablePartitionEntropy_uniformOn_bits`: the uniform law on `Fin N → Bool` has
  entropy `ENNReal.ofReal ((N : ℝ) * Real.log 2)`.
- `TauCeti.countablePartitionEntropy_bits_le`: any measurable `N`-bit label under a probability
  (or zero) measure has entropy at most `ENNReal.ofReal ((N : ℝ) * Real.log 2)`.
-/

@[expose] public section

open MeasureTheory Real

namespace TauCeti

/-- The uniform law on `N`-bit strings `Fin N → Bool` has identity-label entropy `N * log 2`. -/
theorem countablePartitionEntropy_uniformOn_bits (N : ℕ) :
    countablePartitionEntropy
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Bool))) id =
      ENNReal.ofReal ((N : ℝ) * log 2) := by
  rw [countablePartitionEntropy_uniformOn_univ_id]
  simp [Real.log_pow]

/-- Any measurable `N`-bit label under a probability (or zero) measure has entropy at most
`N * log 2`. -/
theorem countablePartitionEntropy_bits_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsZeroOrProbabilityMeasure μ] {N : ℕ} {a : X → Fin N → Bool} (ha : Measurable a) :
    countablePartitionEntropy μ a ≤ ENNReal.ofReal ((N : ℝ) * log 2) := by
  simpa [Real.log_pow] using
    countablePartitionEntropy_le_ofReal_log_card ha Finset.univ (fun _ ↦ Finset.mem_univ _)

end TauCeti
