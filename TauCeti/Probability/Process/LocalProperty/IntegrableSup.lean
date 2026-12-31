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
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Criteria for a locally integrable supremum

On a right-continuous filtration, for a measure which is σ-finite on the initial σ-algebra, a
strongly adapted process `X` with càdlàg paths, whose values at bounded stopping times are
integrable, has locally integrable supremum: the running suprema `⨆ s ≤ t, ‖X s‖ₑ` are integrable
for each of the processes `X` stopped along a localizing sequence. If moreover the filtration has
complete trims, in particular under the usual conditions, it suffices that `X` is strongly
progressive with almost surely càdlàg paths.

Both criteria follow from the bound
`ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_eNorm_le`, for a localizing
sequence `(ρ n)` such that the norm of `X` is at most `n` before `ρ n`. For a strongly adapted
càdlàg process, `ρ n` is the infimum of the times at which `‖X‖` exceeds `n`. This is a stopping
time since the filtration is right-continuous, and the running supremum is measurable since the
paths are right-continuous. For a strongly progressive process, `ρ n` is the infimum of the times at
which `‖X‖` is at least `n`. That this is a stopping time and that the running supremum is
measurable are consequences of the measurable projection theorem, which uses the completeness of the
trims.

## Main statements

* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the criterion
  for strongly adapted càdlàg processes.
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

namespace MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {P : Measure Ω}
  [SigmaFinite (P.trim (ℱ.le ⊥))] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- **Local integrability of the supremum of a strongly adapted càdlàg process.** On a
right-continuous filtration, for a measure which is σ-finite on the initial σ-algebra, a strongly
adapted process with càdlàg paths, whose value at every stopping time bounded by a constant is
integrable, has locally integrable supremum. The filtration need not be complete. -/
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
    fun n t ↦ (hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦
      min_le_right _ _).hasFiniteIntegral
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le hs))

/-- **Local integrability of the supremum of a strongly progressive process.** On a right-continuous
filtration with complete trims of a measure which is σ-finite on the initial σ-algebra, a strongly
progressive process with almost surely càdlàg paths, whose value at every stopping time bounded by a
constant is integrable, has locally integrable supremum. -/
theorem IsStronglyProgressive.hasLocallyIntegrableSup_of_integrable_stoppedValue
    [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (hX : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) → Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X ℱ P := by
  have := polishSpace_of_compactIccSpace ι
  have : SigmaFinite P := .of_trim (ℱ.le ⊥)
  have hρ : IsLocalizingSequence ℱ (fun (n : ℕ) ↦ leastGE (fun t ω ↦ ‖X t ω‖) n) P :=
    hX.isLocalizingSequence_leastGE_norm hc Nat.mono_cast tendsto_natCast_atTop_atTop
  refine hρ.hasLocallyIntegrableSup_of_eNorm_le (hasStronglyMeasurableSupProcess_iff.2 <|
    hX.stronglyMeasurable_uncurry_biSup_eNorm_le P) (a := fun n ↦ ENNReal.ofReal n)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun n ↦ ae_of_all _ fun ω s hs ↦ ?_)
    fun n t ↦ (hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦
      min_le_right _ _).hasFiniteIntegral
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)).le

end MeasureTheory
