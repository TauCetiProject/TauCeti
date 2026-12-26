/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import TauCeti.Probability.Process.Tail.Basic
import TauCeti.InformationTheory.CondExpPartitionEntropy.ReverseFiltration

/-!
# Conditional entropy given the tail of a process

For a process `X 0, X 1, …` with measurable coordinates, the future σ-algebras
`σ(X j : j ≥ n)` (`TauCeti.Probability.tailFamily`) decrease to the tail σ-algebra of the process
(`TauCeti.Probability.tailProcess`). So, for a countable label `a` of finite entropy, the
conditional entropies of `a` given the future σ-algebras increase to its conditional entropy given
the tail.

## Main results

* `TauCeti.Probability.tendsto_condExpCountablePartitionEntropy_tailFamily`: for any process with
  measurable coordinates and a label of finite entropy, the conditional entropies given the future
  σ-algebras converge to the conditional entropy given the tail.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {β : ℕ → Type*}
  [∀ k, MeasurableSpace (β k)]

/-- **Conditioning on the tail.** For a process with measurable coordinates and a countable label
`a` of finite entropy, the conditional entropies of `a` given the future σ-algebras
`σ(X j : j ≥ n)` converge to the conditional entropy of `a` given the tail σ-algebra. -/
theorem tendsto_condExpCountablePartitionEntropy_tailFamily [IsProbabilityMeasure P]
    [Countable ι] {X : (k : ℕ) → Ω → β k} (hX : ∀ k, Measurable (X k)) {a : Ω → ι}
    (ha : countablePartitionEntropy P a ≠ ∞) :
    Tendsto (fun n ↦ condExpCountablePartitionEntropy P (tailFamily X n) a) atTop
      (𝓝 (condExpCountablePartitionEntropy P (tailProcess X) a)) := by
  rw [tailProcess_eq_iInf_tailFamily]
  exact tendsto_condExpCountablePartitionEntropy_iInf (tailFamily_antitone X)
    (tailFamily_le_ambient 0 fun k _ ↦ hX k) ha

end TauCeti.Probability
