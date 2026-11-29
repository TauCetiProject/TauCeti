/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Partition entropy conditioned on a kernel parameter

The conditional entropy of a countable label of the second coordinate given the first
coordinate of a joint law `ρ ⊗ₘ κ` is the integral of its entropy under the kernel measures.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Real
open scoped ENNReal

namespace TauCeti

variable {S X ι : Type*} [mS : MeasurableSpace S] [MeasurableSpace X]
  (ρ : Measure S) [IsProbabilityMeasure ρ] (κ : Kernel S X) [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
/-- The entropy of a measurable countable label is a measurable function of the kernel parameter. -/
theorem measurable_countablePartitionEntropy_kernel [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a) :
    Measurable fun s ↦ countablePartitionEntropy (κ s) a := by
  simp only [countablePartitionEntropy_def, measureReal_def]
  exact Measurable.tsum fun i ↦
    (ENNReal.measurable_ofReal.comp continuous_negMulLog.measurable).comp
      ((κ.measurable_coe (ha (measurableSet_singleton i))).ennreal_toReal)

/-- Conditional atom probabilities for a kernel-product law are given by evaluating the kernel
on the atom at the first coordinate. -/
theorem condAtomProb_comp_snd_ae_eq [StandardBorelSpace X] [Nonempty X] {a : X → ι} {i : ι}
    (ha : MeasurableSet (a ⁻¹' {i})) :
    condAtomProb (ρ ⊗ₘ κ) (mS.comap Prod.fst) (a ∘ Prod.snd) i =ᵐ[ρ ⊗ₘ κ]
      fun z ↦ (κ z.1).real (a ⁻¹' {i}) := by
  have hfst : (ρ ⊗ₘ κ).map Prod.fst = ρ := Measure.fst_compProd ρ κ
  have hκ : condDistrib Prod.snd Prod.fst (ρ ⊗ₘ κ) =ᵐ[(ρ ⊗ₘ κ).map Prod.fst] κ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
    simpa only [hfst, Prod.mk.eta, id_eq] using (Measure.map_id' (μ := ρ ⊗ₘ κ))
  have hκ' : ∀ᵐ z ∂(ρ ⊗ₘ κ), condDistrib Prod.snd Prod.fst (ρ ⊗ₘ κ) z.1 = κ z.1 :=
    (measurable_fst.measurePreserving (ρ ⊗ₘ κ)).quasiMeasurePreserving.ae_eq_comp hκ
  let f : X → ℝ := (a ⁻¹' {i}).indicator 1
  have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator ha
  have hfi : Integrable ((a ∘ Prod.snd ⁻¹' {i}).indicator (1 : S × X → ℝ)) (ρ ⊗ₘ κ) :=
    (integrable_const _).indicator (measurable_snd ha)
  rw [condAtomProb_def]
  refine (condExp_ae_eq_integral_condDistrib measurable_fst measurable_snd.aemeasurable
    hf hfi).trans ?_
  filter_upwards [hκ'] with z hz
  rw [hz]
  simp [f, integral_indicator ha]

/-- Conditional entropy given the parameter in a joint kernel law is the integral of the fiber
entropies. -/
theorem condExpCountablePartitionEntropy_comp_snd [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {a : X → ι}
    (ha : Measurable a) :
    condExpCountablePartitionEntropy (ρ ⊗ₘ κ) (mS.comap Prod.fst) (a ∘ Prod.snd) =
      ∫⁻ s, countablePartitionEntropy (κ s) a ∂ρ := by
  rw [condExpCountablePartitionEntropy_congr (fun i ↦
    (condAtomProb_comp_snd_ae_eq ρ κ (ha (measurableSet_singleton i))).symm)]
  calc
    _ = ∫⁻ s, countablePartitionEntropy (κ s) a ∂((ρ ⊗ₘ κ).map Prod.fst) := by
      rw [lintegral_map (measurable_countablePartitionEntropy_kernel κ ha) measurable_fst]
      simp only [countablePartitionEntropy_def]
    _ = _ := by rw [← Measure.fst, Measure.fst_compProd]

end TauCeti
