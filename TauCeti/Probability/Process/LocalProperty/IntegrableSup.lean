/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.SupremumProcess

/-!
# A criterion for a locally integrable supremum

On a right-continuous filtration with complete trims of a finite measure, a strongly progressive
process `X` with almost surely càdlàg paths, whose values at bounded stopping times are integrable,
has locally integrable supremum: the running suprema `⨆ s ≤ t, ‖X s‖ₑ` are integrable for each of
the processes `X` stopped along a localizing sequence. The hypotheses on the filtration hold under
the usual conditions.

Let `ρ` be the infimum of the times at which `‖X‖` is at least `n`. Before `ρ` the norm is less than
`n`, so up to time `t` the process stopped at `ρ` is bounded in norm by `n + ‖X_{ρ ∧ t}‖`. The paths
being càdlàg, these times form a localizing sequence as `n` runs through `ℕ`. The running supremum
of a strongly progressive process is jointly measurable, so the bound gives its integrability.

By right continuity and Fatou's lemma, a bound on `E‖X_ρ‖` over the stopping times `ρ ≤ t` with
finitely many values holds for all stopping times `ρ ≤ t`. This covers processes, such as
submartingales, for which only stopping times with countably many values are easily handled.

## Main statements

* `MeasureTheory.IsStronglyProgressive.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the
  criterion, with a hypothesis on all bounded stopping times.
* `MeasureTheory.IsStronglyProgressive.hasLocallyIntegrableSup_of_forall_finite_range`: the
  criterion, with a uniform bound over the bounded stopping times with finitely many values.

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

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.IsStronglyProgressive

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P]
  [∀ t, (P.trim (ℱ.le t)).IsComplete] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- **Local integrability of the supremum.** On a right-continuous filtration with complete trims
of a finite measure, a strongly progressive process with almost surely càdlàg paths, whose value at
every stopping time bounded by a constant is integrable, has locally integrable supremum. -/
theorem hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) → Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X ℱ P := by
  let ρ (n : ℕ) : Ω → WithTop ι := leastGE (fun t ω ↦ ‖X t ω‖) n
  have hρ : IsLocalizingSequence ℱ ρ P :=
    hX.isLocalizingSequence_leastGE_norm hc Nat.mono_cast tendsto_natCast_atTop_atTop
  -- only the value at `ρ n` is not controlled by the level `n`
  have hle (n : ℕ) (t : ι) (ω : Ω) : ⨆ s ≤ t, ‖stopIndicator (ρ n) X s ω‖ₑ ≤
      ENNReal.ofReal n + ‖stoppedValue X (fun ω ↦ min (ρ n ω) t) ω‖ₑ := by
    refine (iSup₂_mono fun s _ ↦ ?_).trans (iSup_eNorm_stoppedProcess_le_add fun s hs ↦ ?_)
    · rw [stopIndicator_eq_indicator]
      exact eNorm_indicator_le_eNorm_self _ _
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)).le
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2
    ⟨ρ, hρ, fun n ↦ .of_lintegral_biSup_lt_top ?_ fun t ↦ ?_⟩)
  · exact hasStronglyMeasurableSupProcess_iff.2 <| (isStable_iff_stopIndicator.1
      ℱ.isStable_isStronglyProgressive X hX _
        (hρ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le P
  · refine (lintegral_mono (hle n t)).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _),
      (hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦ min_le_right _ _).hasFiniteIntegral⟩

/-- On a right-continuous filtration with complete trims of a finite measure, let `X` be a strongly
progressive process with almost surely càdlàg paths such that, for every `t`, the expectations
`E‖X_ρ‖` are bounded uniformly over the stopping times `ρ ≤ t` with finitely many values. Then `X`
has locally integrable supremum. -/
theorem hasLocallyIntegrableSup_of_forall_finite_range
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hbdd : ∀ t : ι, ∃ C < ∞, ∀ ρ, IsStoppingTime ℱ ρ → (range ρ).Finite → (∀ ω, ρ ω ≤ t) →
      ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P ≤ C) :
    HasLocallyIntegrableSup X ℱ P := by
  refine hX.hasLocallyIntegrableSup_of_integrable_stoppedValue hc fun t τ hτ hτt ↦ ?_
  obtain ⟨C, hC, hbound⟩ := hbdd t
  have hmeas {ρ : Ω → WithTop ι} (hρ : IsStoppingTime ℱ ρ) :
      AEStronglyMeasurable (stoppedValue X ρ) P :=
    ((hX.stronglyMeasurable_stoppedValue hρ).mono hρ.measurableSpace_le).aestronglyMeasurable
  refine memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2 <|
    (hX.stronglyAdapted.eLpNorm_stoppedValue_le_of_forall_finite_range
      (hc.mono fun ω hω ↦ hω.isRightContinuous) (fun ρ hρ hfin hρt ↦ ?_) hτ hτt).trans_lt hC
  exact (eLpNorm_one_eq_lintegral_eNorm (hmeas hρ)).trans_le (hbound ρ hρ hfin hρt)

end MeasureTheory.IsStronglyProgressive
