/-
Copyright (c) 2023 Rémy Degenne, 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping

/-!
# Conditional expectation given the past of a stopping time

Let `σ` and `τ` be stopping times for a filtration indexed by a second-countable linear order, and
let `f` be a random variable known at time `τ`. On the event `{τ ≤ σ}` the variable `f` is already
known at time `σ`, so if `f` is integrable, conditioning on the past of `σ` leaves it unchanged
there (`MeasureTheory.condExp_stopping_time_ae_eq_restrict_le_of_stronglyMeasurable`). Consequently
conditioning `f` on the past of `σ` or on the past of `min σ τ` gives the same result
(`MeasureTheory.condExp_min_stopping_time_ae_eq_of_stronglyMeasurable`). This second identity needs
no integrability, since both of its sides vanish for a function which is not integrable.

These identities reduce optional sampling of a martingale at two stopping times `σ`, `τ` with `τ`
bounded to sampling at the ordered times `min σ τ ≤ τ`. The proofs are those of Rémy Degenne in
Mathlib's `Mathlib.Probability.Martingale.OptionalSampling`, where `f` is the value at `τ` of a
martingale indexed by a locally finite order.
-/

public section

open Filter Set

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι m} {τ σ : Ω → WithTop ι} {f : Ω → E}

/-- An integrable random variable which is known at the stopping time `τ` is also known at the
stopping time `σ` on the event `{τ ≤ σ}`: there it agrees with its conditional expectation given
the past of `σ`. -/
theorem condExp_stopping_time_ae_eq_restrict_le_of_stronglyMeasurable (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) [SigmaFinite (μ.trim hσ.measurableSpace_le)]
    (hf : StronglyMeasurable[hτ.measurableSpace] f) (hint : Integrable f μ) :
    μ[f | hσ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}] f := by
  have hA := hτ.measurableSet_le_stopping_time hσ
  rw [ae_eq_restrict_iff_indicator_ae_eq (hτ.measurableSpace_le _ hA)]
  refine (condExp_indicator hint (hτ.measurableSet_stopping_time_le hσ)).symm.trans ?_
  refine (condExp_of_stronglyMeasurable hσ.measurableSpace_le ?_
    (hint.indicator (hτ.measurableSpace_le _ hA))).eventuallyEq
  refine StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hA
    (fun t ht ↦ ?_) (hf.indicator hA) (fun ω hω ↦ indicator_of_notMem hω _)
  rw [inter_comm, hτ.measurableSet_inter_le_iff hσ,
    IsStoppingTime.measurableSet_min_iff hτ hσ] at ht
  simpa only [inter_comm] using ht.2

/-- For a random variable known at the stopping time `τ`, conditioning on the past of a stopping
time `σ` is the same as conditioning on the past of `min σ τ`. -/
theorem condExp_min_stopping_time_ae_eq_of_stronglyMeasurable (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) [SigmaFinite (μ.trim (hσ.min hτ).measurableSpace_le)]
    (hf : StronglyMeasurable[hτ.measurableSpace] f) :
    μ[f | (hσ.min hτ).measurableSpace] =ᵐ[μ] μ[f | hσ.measurableSpace] := by
  by_cases hint : Integrable f μ
  swap
  · rw [condExp_of_not_integrable hint, condExp_of_not_integrable hint]
  have hmin : (hσ.min hτ).measurableSpace = (hτ.min hσ).measurableSpace := by
    rw [hσ.measurableSpace_min hτ, hτ.measurableSpace_min hσ, inf_comm]
  have : SigmaFinite (μ.trim (hτ.min hσ).measurableSpace_le) := sigmaFiniteTrim_mono _ hmin.le
  have : SigmaFinite (μ.trim hσ.measurableSpace_le) :=
    sigmaFiniteTrim_mono _ (hσ.measurableSpace_min hτ ▸ inf_le_left)
  have : SigmaFinite (μ.trim hτ.measurableSpace_le) :=
    sigmaFiniteTrim_mono _ (hτ.measurableSpace_min hσ ▸ inf_le_left)
  refine ae_of_ae_restrict_of_ae_restrict_compl {ω | σ ω ≤ τ ω}
    (condExp_min_stopping_time_ae_eq_restrict_le hσ hτ) ?_
  have hle : μ[f | (hσ.min hτ).measurableSpace] =ᵐ[μ.restrict {ω | τ ω ≤ σ ω}]
      μ[f | hσ.measurableSpace] := by
    rw [hmin]
    refine (condExp_min_stopping_time_ae_eq_restrict_le hτ hσ).trans ?_
    rw [condExp_of_stronglyMeasurable hτ.measurableSpace_le hf hint]
    exact (condExp_stopping_time_ae_eq_restrict_le_of_stronglyMeasurable hτ hσ hf hint).symm
  refine ae_mono (Measure.restrict_mono_set μ fun ω hω ↦ ?_) hle
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
  exact hω.le

end MeasureTheory
