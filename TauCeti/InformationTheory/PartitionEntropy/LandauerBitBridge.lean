/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Binary register partition entropy and Landauer heat

Specializes `TauCeti.countablePartitionEntropy` (`PartitionEntropy/Finite.lean`) to `N`-bit
registers `Fin N → Bool` using `Real.log_pow`, and defines the Landauer erasure heat bound
`kB * T * H`.

## Main results

* `TauCeti.entropy_uniformOn_bits`: uniform `N`-bit register entropy is
  `ENNReal.ofReal (N * log 2)`.
* `TauCeti.entropy_bits_le`: measurable `N`-bit labels under a probability (or zero) measure have
  entropy at most `ENNReal.ofReal (N * log 2)`.
* `TauCeti.landauerHeat`: minimum erasure heat `kB * T * H`.
* `TauCeti.landauerHeat_uniformOn_bits`: Landauer heat of a uniform `N`-bit register.
* `TauCeti.landauerHeat_bits_le`: Landauer heat upper bound for any measurable `N`-bit label.
-/

@[expose] public section

open MeasureTheory Real

namespace TauCeti

/-! ## Binary register entropy -/

/-- The uniform law on an `N`-bit register `Fin N → Bool` has entropy `N * log 2`
(direct specialization of `countablePartitionEntropy_uniformOn_univ_id`). -/
lemma entropy_uniformOn_bits (N : ℕ) :
    countablePartitionEntropy
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Bool))) id =
      ENNReal.ofReal ((N : ℝ) * log 2) := by
  rw [countablePartitionEntropy_uniformOn_univ_id]
  simp [Real.log_pow]

/-- Any measurable `N`-bit label under a probability (or zero) measure has entropy
at most `N * log 2`. -/
lemma entropy_bits_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsZeroOrProbabilityMeasure μ] {N : ℕ} {a : X → Fin N → Bool} (ha : Measurable a) :
    countablePartitionEntropy μ a ≤ ENNReal.ofReal ((N : ℝ) * log 2) := by
  simpa [Real.log_pow] using
    countablePartitionEntropy_le_ofReal_log_card ha Finset.univ (fun _ ↦ Finset.mem_univ _)

/-! ## Landauer erasure heat -/

/-- Minimum Landauer erasure heat for an entropy drop `H` at temperature `T` with
Boltzmann constant `kB`. -/
noncomputable def landauerHeat (kB T H : ℝ) : ℝ :=
  kB * T * H

/-- Landauer erasure cost of a uniform `N`-bit register (`Fin N → Bool`) equals
`kB * T * (N * log 2)`. -/
lemma landauerHeat_uniformOn_bits (kB T : ℝ) (N : ℕ) :
    landauerHeat kB T
        (countablePartitionEntropy
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Bool))) id).toReal =
      kB * T * ((N : ℝ) * log 2) := by
  rw [entropy_uniformOn_bits, ENNReal.toReal_ofReal]
  · rfl
  · positivity

/-- For any measurable `N`-bit label, the Landauer erasure heat bound is at most
`kB * T * (N * log 2)` when `0 ≤ kB` and `0 ≤ T`. -/
lemma landauerHeat_bits_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsZeroOrProbabilityMeasure μ] {kB T : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T)
    {N : ℕ} {a : X → Fin N → Bool} (ha : Measurable a) :
    landauerHeat kB T (countablePartitionEntropy μ a).toReal ≤ kB * T * ((N : ℝ) * log 2) := by
  unfold landauerHeat
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hkB hT)
  have hle := entropy_bits_le (μ := μ) ha
  have hne : ENNReal.ofReal ((N : ℝ) * log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

end TauCeti
