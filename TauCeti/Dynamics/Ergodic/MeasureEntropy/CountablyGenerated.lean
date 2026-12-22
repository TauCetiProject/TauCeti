/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.FiniteLabels
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator

/-!
# Measure entropy on countably generated spaces

The finite generating labels of a countably generated space give a single increasing sequence
of entropy rates that is cofinal for every invariant probability.
-/

public section

open MeasureTheory MeasurableSpace
open scoped ENNReal MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X] {μ : Measure X} {T : X → X}

/-- The rates of the finite generating labels increase with the stage of the partition. -/
theorem monotone_partitionEntropyRate_finiteGeneratingLabel [Nonempty X] :
    Monotone fun n ↦ partitionEntropyRate μ T (finiteGeneratingLabel X n) := by
  intro n k hk
  have hm : Measurable[MeasurableSpace.comap (finiteGeneratingLabel X k) inferInstance]
      (finiteGeneratingLabel X n) :=
    Measurable.of_comap_le (monotone_comap_finiteGeneratingLabel X hk)
  let g := Function.extend (finiteGeneratingLabel X k) (finiteGeneratingLabel X n)
    (fun _ ↦ finiteGeneratingLabel X n (Classical.arbitrary X))
  have heq : g ∘ finiteGeneratingLabel X k = finiteGeneratingLabel X n :=
    hm.factorsThrough.extend_comp _
  simpa only [heq] using (partitionEntropyRate_comp_le (μ := μ) T (finiteGeneratingLabel X k) g)

/-- On a countably generated space, a single increasing sequence of finite labels is cofinal
for system entropy, uniformly over all invariant probabilities. -/
theorem measureEntropy_eq_iSup_partitionEntropyRate_finiteGeneratingLabel [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T = ⨆ n, partitionEntropyRate μ T (finiteGeneratingLabel X n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ partitionEntropyRate_le_measureEntropy_of_finite T
    (measurable_finiteGeneratingLabel X n))
  rw [measureEntropy_eq_iSup_fin hT]
  refine iSup₂_le fun n a ↦ iSup_le fun ha ↦ ?_
  exact partitionEntropyRate_le_of_monotone_comap hT (measurable_finiteGeneratingLabel X)
    (monotone_comap_finiteGeneratingLabel X) (fun s hs ↦
      ⟨s, (iSup_comap_finiteGeneratingLabel X).symm ▸ hs, .rfl⟩)
    (fun n ↦ le_iSup (fun k ↦ partitionEntropyRate μ T (finiteGeneratingLabel X k)) n) ha

end TauCeti
