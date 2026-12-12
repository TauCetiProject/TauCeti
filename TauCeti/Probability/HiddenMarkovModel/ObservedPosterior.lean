/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.PathLaw
public import TauCeti.Probability.Kernel.CondDistrib.RadonNikodym

/-!
# Posterior probabilities under the observation law

For each finite record, the posterior mass of a hidden record is the Radon–Nikodym derivative of
its observed subprobability measure with respect to the actual law of the observed record.
For a state at a single time, the numerator measure is its prior mass times its emission law.
Both identities hold simultaneously for all hidden records or states and allow arbitrary
observation spaces and emission references.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]
  [MeasurableSpace Y] (M : HMM S Y)


/-- On one full-measure set of observation records, every finite hidden record has conditional
probability equal to the derivative of its observed subprobability measure. -/
theorem condDistrib_hiddenRecord_apply_singleton_ae_eq_rnDeriv [Nonempty S] (n : ℕ) :
    let O := fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).2
    let H := fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).1
    ∀ᵐ w ∂(M.jointLaw.map O), ∀ x : Fin (n + 1) → S,
      condDistrib H O M.jointLaw w {x} =
        ((M.jointLaw.restrict (H ⁻¹' {x})).map O).rnDeriv
          (M.jointLaw.map O) w := by
  rw [ae_all_iff]
  intro x
  exact condDistrib_apply_ae_eq_rnDeriv _ (by fun_prop)
    (Measurable.aemeasurable (by fun_prop)) (measurableSet_singleton x)

/-- The observed subprobability law of a fixed time-state atom equals the prior mass times its
emission law, independently of the model's choice of reference. -/
theorem map_restrict_state_eq_smul_emitKernel (n : ℕ) (s : S) :
    (M.jointLaw.restrict {p | (p n).1 = s}).map (fun p ↦ (p n).2) =
      (((M.transKernel ^ n) ∘ₘ M.init.toMeasure) {s}) • M.emitKernel s := by
  ext B hB
  have hmap := congrArg (fun μ : Measure (S × Y) ↦ μ ({s} ×ˢ B)) (M.jointLaw_map_eval n)
  rw [Measure.map_apply (by fun_prop) ((measurableSet_singleton s).prod hB),
    Measure.compProd_apply_prod (measurableSet_singleton s) hB,
    lintegral_singleton, mul_comm] at hmap
  rw [Measure.map_apply (by fun_prop) hB,
    Measure.restrict_apply (hB.preimage (by fun_prop)), smul_apply]
  convert hmap using 2
  ext p
  exact and_comm

/-- Given the observation at time n, each posterior state mass is the derivative of its prior
mass times its emission law with respect to the actual law of that observation. -/
theorem condDistrib_state_apply_singleton_ae_eq_rnDeriv [Nonempty S] (n : ℕ) :
    ∀ᵐ y ∂(M.jointLaw.map (fun p ↦ (p n).2)), ∀ s : S,
      condDistrib (fun p : ℕ → S × Y ↦ (p n).1) (fun p ↦ (p n).2) M.jointLaw y {s} =
        ((((M.transKernel ^ n) ∘ₘ M.init.toMeasure) {s}) • M.emitKernel s).rnDeriv
          (M.jointLaw.map (fun p ↦ (p n).2)) y := by
  rw [ae_all_iff]
  intro s
  rw [← M.map_restrict_state_eq_smul_emitKernel n s]
  exact condDistrib_apply_ae_eq_rnDeriv _ (by fun_prop)
    (Measurable.aemeasurable (by fun_prop)) (measurableSet_singleton s)

end TauCeti.HMM

