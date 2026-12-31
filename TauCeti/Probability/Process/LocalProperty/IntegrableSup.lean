/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Criteria for a locally integrable supremum

On a right-continuous filtration and for a finite measure, an adapted process `X` with càdlàg paths,
whose values at bounded stopping times are integrable, has locally integrable supremum: the running
suprema `⨆ s ≤ t, ‖X s‖ₑ` are integrable for each of the processes `X` stopped along a localizing
sequence. If moreover the filtration has complete trims, in particular under the usual conditions,
it suffices that `X` is strongly progressive with almost surely càdlàg paths.

Both criteria follow from the same bound. Let `(ρ n)` be a localizing sequence such that the norm of
`X` is at most a constant `a n` before `ρ n`. Up to time `t` the process stopped at `ρ n` is bounded
in norm by `a n + ‖X_{ρ n ∧ t}‖`, so its running supremum is integrable if it is measurable. For an
adapted càdlàg process, `ρ n` is the first time at which `‖X‖` exceeds `n`. This is a stopping time
since the filtration is right-continuous, and the running supremum is measurable since the paths are
right-continuous. For a strongly progressive process, `ρ n` is the infimum of the times at which
`‖X‖` is at least `n`. That this is a stopping time and that the running supremum is measurable are
consequences of the measurable projection theorem, which uses the completeness of the trims.

## Main statements

* `ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_eNorm_le`: a process which is
  bounded before each time of a localizing sequence and has integrable values at these times.
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the criterion
  for adapted càdlàg processes.
* `MeasureTheory.IsStronglyProgressive.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the
  criterion for strongly progressive processes, on a filtration with complete trims.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §1.

## Provenance

The criterion for strongly progressive processes corresponds to a result of brownian-motion
(https://github.com/RemyDegenne/brownian-motion, commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`,
Apache 2.0), file `BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne. No code was
copied; the statements and proofs here are written from the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

/-- Let `(ρ n)` be a localizing sequence such that almost surely the norm of `X` is at most a finite
constant `a n` before `ρ n`. If the running supremum of `X` is measurable and the values of `X` at
the times `min (ρ n) t` are integrable for a finite measure, then `X` has locally integrable
supremum. -/
theorem ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_eNorm_le
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    {X : ι → Ω → E} {ρ : ℕ → Ω → WithTop ι} (hρ : IsLocalizingSequence ℱ ρ P)
    (hX : HasStronglyMeasurableSupProcess X) {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ∞)
    (hle : ∀ n, ∀ᵐ ω ∂P, ∀ s : ι, s < ρ n ω → ‖X s ω‖ₑ ≤ a n)
    (hint : ∀ n (t : ι), Integrable (stoppedValue X fun ω ↦ min (ρ n ω) t) P) :
    HasLocallyIntegrableSup X ℱ P := by
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2
    ⟨ρ, hρ, fun n ↦ .of_lintegral_biSup_lt_top (isStable_iff_stopIndicator.1
      ℱ.isStable_hasStronglyMeasurableSupProcess X hX _ (hρ.isStoppingTime n)) fun t ↦ ?_⟩)
  -- only the value at `ρ n` is not controlled by `a n`
  have hbound : ∀ᵐ ω ∂P, ⨆ s ≤ t, ‖stopIndicator (ρ n) X s ω‖ₑ ≤
      a n + ‖stoppedValue X (fun ω ↦ min (ρ n ω) t) ω‖ₑ := by
    filter_upwards [hle n] with ω hω
    refine (iSup₂_mono fun s _ ↦ ?_).trans (iSup_eNorm_stoppedProcess_le_add hω)
    rw [stopIndicator_eq_indicator]
    exact eNorm_indicator_le_eNorm_self _ _
  refine (lintegral_mono_ae hbound).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ha n).lt_top (measure_lt_top P _),
    (hint n t).hasFiniteIntegral⟩

namespace MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω}
  [IsFiniteMeasure P] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- **Local integrability of the supremum of an adapted càdlàg process.** On a right-continuous
filtration and for a finite measure, a strongly adapted process with càdlàg paths, whose value at
every stopping time bounded by a constant is integrable, has locally integrable supremum. The
filtration need not be complete. -/
theorem StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) → Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X ℱ P := by
  have hcn (ω : Ω) : IsCadlag fun t ↦ ‖X t ω‖ := (hc ω).continuous_comp continuous_norm
  have hρ : IsLocalizingSequence ℱ
      (fun (n : ℕ) ω ↦ Function.hittingAfter (fun t ↦ ‖X t ω‖) (Set.Ioi (n : ℝ)) ⊥) P :=
    { isStoppingTime _ := Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
        (fun t ↦ (hX t).norm.measurable) (fun ω ↦ (hcn ω).isRightContinuous) isOpen_Ioi ⊥
      -- the norm exceeds `n` no sooner than it reaches `n`
      tendsto_top := ae_of_all _ fun ω ↦ tendsto_nhds_top_mono'
        ((hcn ω).tendsto_hittingAfter_Ici tendsto_natCast_atTop_atTop ⊥)
        fun _ ↦ Function.hittingAfter_set_antitone _ ⊥ Set.Ioi_subset_Ici_self
      mono := ae_of_all _ fun _ _ _ hij ↦
        Function.hittingAfter_set_antitone _ ⊥ (Set.Ioi_subset_Ioi (Nat.cast_le.2 hij)) }
  refine hρ.hasLocallyIntegrableSup_of_eNorm_le (hasStronglyMeasurableSupProcess_iff.2 <|
    hX.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous fun ω ↦
      (hc ω).isRightContinuous) (a := fun n ↦ ENNReal.ofReal n) (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun n ↦ ae_of_all _ fun ω s hs ↦ ?_)
    fun n t ↦ hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦ min_le_right _ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le hs))

/-- **Local integrability of the supremum of a strongly progressive process.** On a right-continuous
filtration with complete trims of a finite measure, a strongly progressive process with almost
surely càdlàg paths, whose value at every stopping time bounded by a constant is integrable, has
locally integrable supremum. -/
theorem IsStronglyProgressive.hasLocallyIntegrableSup_of_integrable_stoppedValue
    [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) → Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X ℱ P := by
  have := polishSpace_of_compactIccSpace ι
  have hρ : IsLocalizingSequence ℱ (fun (n : ℕ) ↦ leastGE (fun t ω ↦ ‖X t ω‖) n) P :=
    hX.isLocalizingSequence_leastGE_norm hc Nat.mono_cast tendsto_natCast_atTop_atTop
  refine hρ.hasLocallyIntegrableSup_of_eNorm_le (hasStronglyMeasurableSupProcess_iff.2 <|
    hX.stronglyMeasurable_uncurry_biSup_eNorm_le P) (a := fun n ↦ ENNReal.ofReal n)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun n ↦ ae_of_all _ fun ω s hs ↦ ?_)
    fun n t ↦ hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦ min_le_right _ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)).le

end MeasureTheory
