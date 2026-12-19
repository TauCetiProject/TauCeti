/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
import TauCeti.InformationTheory.CondExpPartitionEntropy.Convergence
import TauCeti.Probability.Martingale.Convergence

/-!
# Conditional entropy along decreasing σ-algebras

For a decreasing sequence of σ-algebras `m n`, conditional entropy converges to its value
conditioned on `⨅ n, m n`. The conditional atom probabilities converge by Lévy's downward
theorem. For a countable label of finite entropy the unconditional atom entropies dominate the
conditional terms. Since the sequence of entropies increases, the limit equals its supremum.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}
  {m : ℕ → MeasurableSpace X}

/-- **Continuity along decreasing σ-algebras.** For a probability measure, a decreasing
sequence of σ-algebras and a countable label of finite entropy,
`H(P | m n) → H(P | ⨅ n, m n)`. -/
theorem tendsto_condExpCountablePartitionEntropy_iInf [IsProbabilityMeasure μ] [Countable ι]
    (hm : Antitone m) (hmX : m 0 ≤ mX) {a : X → ι} (ha : countablePartitionEntropy μ a ≠ ∞) :
    Tendsto (fun n ↦ condExpCountablePartitionEntropy μ (m n) a) atTop
      (𝓝 (condExpCountablePartitionEntropy μ (⨅ n, m n) a)) := by
  apply tendsto_condExpCountablePartitionEntropy_of_tendsto_condAtomProb ha
  intro i
  simpa only [condAtomProb_def] using
    tendsto_ae_condExp_iInf (μ := μ) hm hmX ((a ⁻¹' {i}).indicator (1 : X → ℝ))

/-- The conditional entropies along a decreasing sequence of σ-algebras increase to their
value at the intersection. -/
theorem condExpCountablePartitionEntropy_iInf_eq_iSup [IsProbabilityMeasure μ] [Countable ι]
    (hm : Antitone m) (hmX : m 0 ≤ mX) {a : X → ι} (ha : countablePartitionEntropy μ a ≠ ∞) :
    condExpCountablePartitionEntropy μ (⨅ n, m n) a =
      ⨆ n, condExpCountablePartitionEntropy μ (m n) a :=
  tendsto_nhds_unique (tendsto_condExpCountablePartitionEntropy_iInf hm hmX ha)
    (tendsto_atTop_iSup fun _ _ hnk ↦ condExpCountablePartitionEntropy_anti (hm hnk) a)

end TauCeti
