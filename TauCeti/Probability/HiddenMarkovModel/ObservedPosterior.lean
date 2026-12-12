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
The identity holds simultaneously for all hidden records and allows arbitrary observation
spaces and emission references. In the density formulation of the smoothing problem, identifying
both measures against a common σ-finite reference turns this derivative into the ratio of
joint density to likelihood by `Measure.rnDeriv_eq_div`.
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

end TauCeti.HMM
