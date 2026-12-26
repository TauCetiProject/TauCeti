/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Conditional
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Entropy after one kernel step

The entropy of the joint law of a countable state and an outcome sampled by a Markov kernel
is the state entropy plus the average entropy of the kernel. Forgetting the state, the entropy of
a countable label under the mixture `κ ∘ₘ μ` is at most the state entropy plus its average
entropy under the kernel; together
with concavity (`TauCeti.lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp`)
this pins the entropy of a mixture between the average entropy of its components and that average
plus the entropy of the mixing law.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- **The composition-product chain rule.** The entropy of the pair is the entropy of the first
coordinate plus the expected entropy of the next coordinate under the kernel. -/
theorem countablePartitionEntropy_id_compProd [Countable α] [Countable β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    countablePartitionEntropy (μ ⊗ₘ κ) id =
      countablePartitionEntropy μ id + ∫⁻ x, countablePartitionEntropy (κ x) id ∂μ := by
  have hfst : MeasurePreserving (Prod.fst : α × β → α) (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hH : countablePartitionEntropy (μ ⊗ₘ κ) Prod.fst = countablePartitionEntropy μ id :=
    countablePartitionEntropy_comp_of_measurePreserving hfst measurable_id
  rw [← countablePartitionEntropy_comp_of_injective (μ := μ ⊗ₘ κ) id Prod.swap_injective]
  simp only [Function.comp_def, id_eq, Prod.swap]
  rw [countablePartitionEntropy_pair_eq_add measurable_snd Prod.fst, hH]
  congr 1
  rw [conditionalPartitionEntropy_eq_tsum_cond _ measurable_fst, lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  have hm : (μ ⊗ₘ κ) (Prod.fst ⁻¹' {x}) = μ {x} :=
    hfst.measure_preimage (measurableSet_singleton x).nullMeasurableSet
  rw [hm, mul_comm]
  by_cases hx : μ {x} = 0
  · simp [hx]
  congr 1
  rw [countablePartitionEntropy_def, countablePartitionEntropy_def]
  refine tsum_congr fun y ↦ ?_
  have hset : Prod.fst ⁻¹' ({x} : Set α) ∩ Prod.snd ⁻¹' ({y} : Set β) = {x} ×ˢ {y} := by
    ext p
    rfl
  have hmass : (μ ⊗ₘ κ) ({x} ×ˢ {y}) = μ {x} * κ x {y} := by
    rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, mul_comm]
  simp only [measureReal_def, preimage_id]
  rw [cond_apply (measurable_fst (measurableSet_singleton _)), hm, hset, hmass,
    ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]

/-- **Entropy of a mixture.** The entropy of a measurable countable label `ξ` under the mixture
`κ ∘ₘ μ` of the laws `κ x` is at most the entropy of the mixing law `μ` plus the average entropy
of `ξ` under the kernel. -/
theorem countablePartitionEntropy_comp_le_add_lintegral [Countable α] {X ι : Type*}
    [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (μ : Measure α) [IsZeroOrProbabilityMeasure μ] (κ : Kernel α X) [IsMarkovKernel κ]
    {ξ : X → ι} (hξ : Measurable ξ) :
    countablePartitionEntropy (κ ∘ₘ μ) ξ ≤
      countablePartitionEntropy μ id + ∫⁻ x, countablePartitionEntropy (κ x) ξ ∂μ := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  -- Push everything forward to the countable label space `ι`.
  have hmap (ν : Measure X) :
      countablePartitionEntropy ν ξ = countablePartitionEntropy (ν.map ξ) id :=
    countablePartitionEntropy_comp_of_measurePreserving (a := id) ⟨hξ, rfl⟩ measurable_id
  have := Kernel.IsMarkovKernel.map κ hξ
  -- The mixture is then the second marginal of `μ ⊗ₘ κ.map ξ`, a coarsening of the pair.
  have hsnd : MeasurePreserving (Prod.snd : α × ι → ι) (μ ⊗ₘ κ.map ξ) (κ.map ξ ∘ₘ μ) :=
    ⟨measurable_snd, Measure.snd_compProd μ _⟩
  simp_rw [hmap, Measure.map_comp _ _ hξ, ← Kernel.map_apply κ hξ]
  rw [← countablePartitionEntropy_comp_of_measurePreserving hsnd measurable_id,
    ← countablePartitionEntropy_id_compProd]
  exact countablePartitionEntropy_comp_le id Prod.snd

end TauCeti
