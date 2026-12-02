/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic

/-!
# Joins of entropy-rate labels

The entropy rate of a joined pair of labels is at most the sum of their rates.
Composing a label with the measure-preserving map keeps its rate unchanged.
-/

public section

namespace TauCeti

open Filter MeasureTheory Function Topology
open scoped ENNReal

variable {X ι κ : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Precomposing a measurable label with the system map preserves its entropy rate. -/
theorem partitionEntropyRate_comp_self [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hT : MeasurePreserving T μ μ) {a : X → ι} (ha : Measurable a) :
    partitionEntropyRate μ T (a ∘ T) = partitionEntropyRate μ T a := by
  have he (n : ℕ) : iteratedPartitionLabel T (a ∘ T) n = iteratedPartitionLabel T a n ∘ T := by
    funext x i
    simp only [iteratedPartitionLabel_apply, Function.comp_apply, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply']
  simp only [partitionEntropyRate_def, he, countablePartitionEntropy_comp_of_measurePreserving
    hT (measurable_iteratedPartitionLabel hT.measurable ha _)]

/-- Joining two countable measurable labels has entropy rate at most the sum of their rates. -/
theorem partitionEntropyRate_pair_le_add [IsZeroOrProbabilityMeasure μ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ]
    (hT : MeasurePreserving T μ μ) {a : X → ι} {b : X → κ} (ha : Measurable a)
    (hb : Measurable b) :
    partitionEntropyRate μ T (fun x ↦ (a x, b x)) ≤
      partitionEntropyRate μ T a + partitionEntropyRate μ T b := by
  refine le_of_tendsto_of_tendsto (tendsto_partitionEntropyRate hT (ha.prodMk hb))
    ((tendsto_partitionEntropyRate hT ha).add (tendsto_partitionEntropyRate hT hb)) ?_
  refine Eventually.of_forall fun n ↦ ?_
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ ι) (fun _ ↦ κ)
  have he : e ∘ iteratedPartitionLabel T (fun x ↦ (a x, b x)) n =
      fun x ↦ (iteratedPartitionLabel T a n x, iteratedPartitionLabel T b n x) := by
    funext x
    apply Prod.ext <;> funext k <;> simp [e, iteratedPartitionLabel_apply]
  dsimp only
  rw [← countablePartitionEntropy_comp_of_injective
    (iteratedPartitionLabel T (fun x ↦ (a x, b x)) n) e.injective, he, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right
    (countablePartitionEntropy_pair_le_add (measurable_iteratedPartitionLabel hT.measurable ha n)
      (measurable_iteratedPartitionLabel hT.measurable hb n)) _

end TauCeti
