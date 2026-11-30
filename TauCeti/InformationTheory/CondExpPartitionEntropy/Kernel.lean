/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.InformationTheory.PartitionEntropy.Kernel

/-!
# Conditional partition entropy and kernels

The conditional entropy of a countable label of the second coordinate given the first
coordinate of a joint law `ρ ⊗ₘ κ` is the integral of its entropy under the kernel measures.
On a standard Borel space, the analogous formula for a sub-σ-algebra integrates
the entropy of the label under the conditional-expectation kernel.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Real
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {S X ι : Type*} [mS : MeasurableSpace S] [MeasurableSpace X]
  (ρ : Measure S) [IsProbabilityMeasure ρ] (κ : Kernel S X) [IsMarkovKernel κ]

/-- Conditional atom probabilities for a kernel-product law are given by evaluating the kernel
on the atom at the first coordinate. -/
theorem _root_.MeasureTheory.Measure.condAtomProb_comp_snd_ae_eq [StandardBorelSpace X]
    [Nonempty X] {a : X → ι} {i : ι}
    (ha : MeasurableSet (a ⁻¹' {i})) :
    condAtomProb (ρ ⊗ₘ κ) (mS.comap Prod.fst) (a ∘ Prod.snd) i =ᵐ[ρ ⊗ₘ κ]
      fun z ↦ (κ z.1).real (a ⁻¹' {i}) := by
  have hfst : (ρ ⊗ₘ κ).map Prod.fst = ρ := Measure.fst_compProd ρ κ
  have hκ : condDistrib Prod.snd Prod.fst (ρ ⊗ₘ κ) =ᵐ[(ρ ⊗ₘ κ).map Prod.fst] κ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
    simpa only [hfst, Prod.mk.eta, id_eq] using (Measure.map_id' (μ := ρ ⊗ₘ κ))
  have hκ' : ∀ᵐ z ∂(ρ ⊗ₘ κ), condDistrib Prod.snd Prod.fst (ρ ⊗ₘ κ) z.1 = κ z.1 :=
    (measurable_fst.measurePreserving (ρ ⊗ₘ κ)).quasiMeasurePreserving.ae_eq_comp hκ
  rw [condAtomProb_def]
  refine (condDistrib_ae_eq_condExp measurable_fst measurable_snd ha).symm.trans ?_
  exact hκ'.mono fun _ hz ↦ congrArg (fun μ : Measure X ↦ μ.real (a ⁻¹' {i})) hz

/-- Conditional entropy given the parameter in a joint kernel law is the integral of the fiber
entropies. -/
theorem _root_.MeasureTheory.Measure.condExpCountablePartitionEntropy_comp_snd
    [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {a : X → ι}
    (ha : Measurable a) :
    condExpCountablePartitionEntropy (ρ ⊗ₘ κ) (mS.comap Prod.fst) (a ∘ Prod.snd) =
      ∫⁻ s, countablePartitionEntropy (κ s) a ∂ρ := by
  rw [condExpCountablePartitionEntropy_congr (fun i ↦
    (ρ.condAtomProb_comp_snd_ae_eq κ (ha (measurableSet_singleton i))).symm)]
  calc
    _ = ∫⁻ s, countablePartitionEntropy (κ s) a ∂((ρ ⊗ₘ κ).map Prod.fst) := by
      rw [lintegral_map (κ.measurable_countablePartitionEntropy ha) measurable_fst]
      simp only [countablePartitionEntropy_def]
    _ = _ := by rw [← Measure.fst, Measure.fst_compProd]

section CondExp

variable {X ι : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Countable ι] {a : X → ι}

/-- The entropy under the conditional law agrees almost everywhere with the sum computed from
conditional probabilities, for a countable label with measurable atoms. -/
theorem ae_countablePartitionEntropy_condExpKernel_eq (hm : m ≤ mX)
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    (fun x ↦ countablePartitionEntropy (condExpKernel μ m x) a) =ᵐ[μ]
      fun x ↦ ∑' i, ENNReal.ofReal (negMulLog (condAtomProb μ m a i x)) := by
  have ha' (i : ι) : (fun x ↦ (condExpKernel μ m x).real (a ⁻¹' {i})) =ᵐ[μ]
      condAtomProb μ m a i := by
    rw [condAtomProb_def]
    exact condExpKernel_ae_eq_condExp hm (ha i)
  filter_upwards [ae_all_iff.2 ha'] with x hx
  rw [countablePartitionEntropy_def]
  exact tsum_congr fun i ↦ by rw [hx i]

/-- The conditional entropy given a sub-σ-algebra is the integral of the label entropy under
its conditional law. -/
theorem condExpCountablePartitionEntropy_eq_lintegral_condExpKernel (hm : m ≤ mX)
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    condExpCountablePartitionEntropy μ m a =
      ∫⁻ x, countablePartitionEntropy (condExpKernel μ m x) a ∂μ := by
  rw [condExpCountablePartitionEntropy_def]
  exact lintegral_congr_ae (ae_countablePartitionEntropy_condExpKernel_eq hm ha).symm

end CondExp

end TauCeti
