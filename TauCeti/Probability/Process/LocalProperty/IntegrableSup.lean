/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.HittingTime.LevelCrossing
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Processes with locally integrable supremum

This file gives a criterion for the running suprema `⨆ s ≤ t, ‖X s‖ₑ` of a càdlàg process `X` to be
locally integrable, that is, integrable for each of the processes `X` stopped along a localizing
sequence. On a filtration satisfying the usual conditions, it suffices that the values of `X` at
bounded stopping times are integrable.

Let `ρ` be the first time at which `‖X‖` reaches the level `K`. Before `ρ` the norm is less than
`K`, so up to time `t` the process stopped at `ρ` is bounded in norm by `K + ‖X_{ρ ∧ t}‖`. The paths
being càdlàg, these times form a localizing sequence as `K` runs through `ℕ`. By right continuity
and Fatou's lemma, a bound on `E‖X_ρ‖` over the stopping times `ρ ≤ t` with finitely many values
holds for all stopping times `ρ ≤ t`; this covers processes, such as submartingales, for which only
stopping times with countably many values are easily handled.

## Main statements

* `MeasureTheory.biSup_eNorm_stopIndicator_le`: stopping a process does not increase its running
  suprema.
* `MeasureTheory.Filtration.isStable_lintegral_biSup_eNorm_lt_top`: the processes whose running
  suprema have finite integral form a stable class.
* `MeasureTheory.biSup_eNorm_stopIndicator_leastGE_le` and
  `MeasureTheory.lintegral_biSup_eNorm_stopIndicator_leastGE_le`: the bound of the running supremum
  of a process stopped when its norm reaches a level, pointwise and integrated.
* `MeasureTheory.StronglyAdapted.lintegral_eNorm_stoppedValue_le_of_forall_finite_range`: a bound on
  `E‖X_ρ‖` over the stopping times `ρ ≤ t` with finitely many values holds for all of them.
* `MeasureTheory.IsStronglyProgressive.locally_lintegral_biSup_eNorm_lt_top_of_stoppedValue` and
  `MeasureTheory.IsStronglyProgressive.locally_lintegral_biSup_eNorm_lt_top_of_forall_finite_range`:
  the criterion, with a hypothesis on all bounded stopping times, or a uniform one on those with
  finitely many values.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §1.

## Provenance

The criterion corresponds to a result of brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`,
Apache 2.0), file `BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne. No code was
copied; the statements and proofs here are written from the mathematics.
-/

public section

open Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Stop

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]

/-- Stopping a process, and replacing it by zero where the stopping time is `⊥`, does not increase
the supremum of its extended norm up to a time `t`. -/
theorem biSup_eNorm_stopIndicator_le [TopologicalSpace E] [ESeminormedAddMonoid E]
    (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    ⨆ s ≤ t, ‖stopIndicator τ X s ω‖ₑ ≤ ⨆ s ≤ t, ‖X s ω‖ₑ :=
  iSup₂_le fun s hs ↦ (eNorm_stopIndicator_le_biSup τ X s ω).trans <|
    iSup₂_le fun u hu ↦ iSup_le fun _ ↦ le_iSup₂_of_le u (hu.trans hs) le_rfl

/-- The processes `X` such that `⨆ s ≤ t, ‖X s‖ₑ` has finite integral for every `t` form a stable
class. -/
theorem Filtration.isStable_lintegral_biSup_eNorm_lt_top [TopologicalSpace E]
    [ESeminormedAddMonoid E] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ι mΩ) (P : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P < ∞ :=
  isStable_iff_stopIndicator.2 fun X hX τ _ t ↦
    (lintegral_mono fun ω ↦ biSup_eNorm_stopIndicator_le τ X t ω).trans_lt (hX t)

end Stop

section Level

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [SeminormedAddGroup E]

/-- Let `ρ` be the first time at which the norm of a process reaches the level `K`. Up to time `t`,
the process stopped at `ρ` is bounded in norm by `K` plus the norm of the process at the time
`min ρ t`. -/
theorem biSup_eNorm_stopIndicator_leastGE_le (X : ι → Ω → E) (K : ℝ) (t : ι) (ω : Ω) :
    ⨆ s ≤ t, ‖stopIndicator (leastGE (fun u ω ↦ ‖X u ω‖) K) X s ω‖ₑ ≤ ENNReal.ofReal K +
      ‖stoppedValue X (fun ω ↦ min (leastGE (fun u ω ↦ ‖X u ω‖) K ω) t) ω‖ₑ := by
  refine le_trans (iSup₂_mono fun s _ ↦ ?_)
    ((biSup_eNorm_stoppedProcess_leastGE_le X K t ω).trans (add_le_add_right ?_ _))
  · rw [stopIndicator_eq_indicator]
    exact eNorm_indicator_le_eNorm_self _ _
  · refine indicator_le' (fun ω hω ↦ ?_) (fun ω _ ↦ zero_le (a := ‖stoppedValue X _ ω‖ₑ)) ω
    rw [stoppedValue, stoppedValue, min_eq_left (show _ ≤ (t : WithTop ι) from hω)]

/-- Let `ρ` be the first time at which the norm of a process reaches the level `K`. The supremum up
to time `t` of the norm of the process stopped at `ρ` has integral at most `K P(Ω)` plus the
integral of the norm of the process at the time `min ρ t`. -/
theorem lintegral_biSup_eNorm_stopIndicator_leastGE_le {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : ι → Ω → E) (K : ℝ) (t : ι) :
    ∫⁻ ω, ⨆ s ≤ t, ‖stopIndicator (leastGE (fun u ω ↦ ‖X u ω‖) K) X s ω‖ₑ ∂P ≤
      ENNReal.ofReal K * P univ +
        ∫⁻ ω, ‖stoppedValue X (fun ω ↦ min (leastGE (fun u ω ↦ ‖X u ω‖) K ω) t) ω‖ₑ ∂P :=
  (lintegral_mono fun ω ↦ biSup_eNorm_stopIndicator_leastGE_le X K t ω).trans_eq <| by
    rw [lintegral_add_left measurable_const, lintegral_const]

end Level

section StoppedValue

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- Let `X` be an adapted process with almost surely right-continuous paths. A bound on
`E‖X_ρ‖`, common to all stopping times `ρ ≤ t` with finitely many values, holds for every stopping
time `τ ≤ t`. -/
theorem StronglyAdapted.lintegral_eNorm_stoppedValue_le_of_forall_finite_range [Nonempty ι]
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {t : ι} {C : ℝ≥0∞}
    (hC : ∀ ρ, IsStoppingTime ℱ ρ → (range ρ).Finite → (∀ ω, ρ ω ≤ t) →
      ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P ≤ C)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) :
    ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P ≤ C := by
  obtain ⟨ρ, hρ, hfin, -, hle, hρt, hlim⟩ :=
    hτ.exists_seq_antitone_finite_range_tendsto_of_le_const hb
  have hae := TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le (μ := P)
    (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)) (.of_forall hlim)
    (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) hc
  -- Fatou's lemma
  rw [lintegral_congr_ae (hae.mono fun ω hω ↦ hω.eNorm.liminf_eq.symm)]
  refine (lintegral_liminf_le' fun n ↦ ?_).trans
    (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
  · exact ((hX.stronglyMeasurable_stoppedValue_of_countable_range (hρ n)
      (hfin n).countable).mono (hρ n).measurableSpace_le).aestronglyMeasurable.eNorm
  · obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hC _ (hρ n) (hfin n) (hρt n))

end StoppedValue

end MeasureTheory

namespace MeasureTheory.IsStronglyProgressive

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous]
  {P : Measure Ω} [IsFiniteMeasure P] [ℱ.IsComplete P] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- **Local integrability of the supremum.** Let `X` be a strongly progressive process with almost
surely càdlàg paths, on a filtration satisfying the usual conditions, such that `E‖X_τ‖` is finite
for every stopping time `τ` bounded by a constant. Then `⨆ s ≤ t, ‖X s‖ₑ` has locally a finite
integral for every `t`. The process is localized at the first times at which `‖X‖` reaches the
levels `n`. -/
theorem locally_lintegral_biSup_eNorm_lt_top_of_stoppedValue
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) →
      ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P < ∞) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P := by
  have hloc := hX.isLocalizingSequence_leastGE_norm hc Nat.mono_cast tendsto_natCast_atTop_atTop
  refine locally_iff_stopIndicator.2 ⟨_, hloc, fun n t ↦ ?_⟩
  refine (lintegral_biSup_eNorm_stopIndicator_leastGE_le P X n t).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _), ?_⟩)
  exact hint t _ ((hloc.isStoppingTime n).min_const t) fun _ ↦ min_le_right _ _

/-- Let `X` be a strongly progressive process with almost surely càdlàg paths, on a filtration
satisfying the usual conditions, such that for every `t` the expectations `E‖X_ρ‖` are bounded
uniformly over the stopping times `ρ ≤ t` with finitely many values. Then `⨆ s ≤ t, ‖X s‖ₑ` has
locally a finite integral for every `t`. -/
theorem locally_lintegral_biSup_eNorm_lt_top_of_forall_finite_range
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hbdd : ∀ t : ι, ∃ C < ∞, ∀ ρ, IsStoppingTime ℱ ρ → (range ρ).Finite → (∀ ω, ρ ω ≤ t) →
      ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P ≤ C) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P := by
  refine hX.locally_lintegral_biSup_eNorm_lt_top_of_stoppedValue hc fun t τ hτ hτt ↦ ?_
  obtain ⟨C, hC, hbound⟩ := hbdd t
  exact (hX.stronglyAdapted.lintegral_eNorm_stoppedValue_le_of_forall_finite_range
    (hc.mono fun ω hω ↦ hω.isRightContinuous) hbound hτ hτt).trans_lt hC

end MeasureTheory.IsStronglyProgressive
