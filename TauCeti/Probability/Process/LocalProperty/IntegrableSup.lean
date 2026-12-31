/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Topology.Order.LeftRight

/-!
# Criteria for a locally integrable supremum

Let the measure be σ-finite on the initial σ-algebra, and let `X` be a process whose values at
bounded stopping times are integrable and whose paths are almost surely bounded on every interval
`[⊥, t]`. This file proves that `X` has locally integrable supremum in two cases: the running
suprema `⨆ s ≤ t, ‖X s‖ₑ` are integrable for each of the processes `X` stopped along a localizing
sequence.

* `X` is strongly adapted with right-continuous paths. Nothing is assumed of the filtration.
* `X` is strongly progressive, and the filtration is right-continuous with complete trims, in
  particular under the usual conditions. The paths need not be right-continuous.

Càdlàg paths are bounded on every interval `[⊥, t]`, so the criteria apply to processes with càdlàg
paths.

Both criteria follow from the bound
`ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_eNorm_le`, for a localizing
sequence `(ρ n)` such that the norm of `X` is at most `n` before `ρ n`. For a strongly adapted
process with right-continuous paths, `ρ n` is the infimum of the times at which the running supremum
of `‖X‖` is at least `n`. The running supremum is adapted, nondecreasing and right-continuous, so
this is a stopping time for every filtration. For a strongly progressive process, `ρ n` is the
infimum of the times at which `‖X‖` is at least `n`. That this is a stopping time and that the
running supremum is measurable are consequences of the measurable projection theorem, which uses the
completeness of the trims.

## Main statements

* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the criterion
  for strongly adapted processes with right-continuous paths.
* `MeasureTheory.IsStronglyProgressive.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the
  criterion for strongly progressive processes, on a right-continuous filtration with complete
  trims.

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

namespace MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {P : Measure Ω} [SigmaFinite (P.trim (ℱ.le ⊥))]
  [NormedAddCommGroup E] {X : ι → Ω → E}

/-- **Local integrability of the supremum of a strongly adapted right-continuous process.** For a
measure which is σ-finite on the initial σ-algebra, a strongly adapted process with right-continuous
paths, almost surely bounded on every interval `[⊥, t]`, whose value at every stopping time bounded
by a constant is integrable, has locally integrable supremum. The filtration need be neither
right-continuous nor complete. The conditions on the paths hold if they are càdlàg. -/
theorem StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsRightContinuous (X · ω))
    (hb : ∀ᵐ ω ∂P, ∀ t, BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc ⊥ t))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) → Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X ℱ P := by
  -- the running supremum is adapted, nondecreasing and right-continuous
  have hcn (ω : Ω) : IsRightContinuous fun t ↦ ‖X t ω‖ₑ := fun t ↦
    continuous_eNorm.continuousAt.comp_continuousWithinAt (hc ω t)
  have hY : Adapted ℱ fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ :=
    (Adapted.isProgressive_biSup_le_of_isRightContinuous (fun t ↦ (hX t).eNorm) hcn).adapted
  have hmono (ω : Ω) : Monotone fun t ↦ ⨆ s ≤ t, ‖X s ω‖ₑ := fun _ _ hst ↦
    biSup_mono fun _ hr ↦ hr.trans hst
  have hrc (ω : Ω) : IsRightContinuous fun t ↦ ⨆ s ≤ t, ‖X s ω‖ₑ := by
    simpa only [sSup_image, Set.mem_Iic] using (hcn ω).sSup_image_Iic fun _ ↦ OrderTop.bddAbove _
  have hfin : ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ ≠ ∞ := hb.mono fun ω hω t ↦ by
    obtain ⟨C, hC⟩ := hω t
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun s hs ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC ⟨s, ⟨bot_le, hs⟩, rfl⟩)
  have hρ := hY.isLocalizingSequence_hittingAfter_Ici
    (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.1 (hrc ω)) hmono P hfin
    ENNReal.tendsto_nat_nhds_top Nat.mono_cast ⊥
  refine hρ.hasLocallyIntegrableSup_of_eNorm_le (hasStronglyMeasurableSupProcess_iff.2 <|
    hX.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous hc) (a := fun n ↦ n)
    ENNReal.natCast_ne_top (fun n ↦ ae_of_all _ fun ω s hs ↦ ?_)
    fun n t ↦ (hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦
      min_le_right _ _).hasFiniteIntegral
  exact (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖X r ω‖ₑ) s le_rfl).trans
    (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)).le

/-- **Local integrability of the supremum of a strongly progressive process.** On a right-continuous
filtration with complete trims of a measure which is σ-finite on the initial σ-algebra, a strongly
progressive process with paths almost surely bounded on every interval `[⊥, t]`, in particular with
almost surely càdlàg paths, whose value at every stopping time bounded by a constant is integrable,
has locally integrable supremum. -/
theorem IsStronglyProgressive.hasLocallyIntegrableSup_of_integrable_stoppedValue
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete] (hX : IsStronglyProgressive ℱ X)
    (hb : ∀ᵐ ω ∂P, ∀ t, BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc ⊥ t))
    (hint : ∀ (t : ι) τ, IsStoppingTime ℱ τ → (∀ ω, τ ω ≤ t) → Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X ℱ P := by
  have := polishSpace_of_compactIccSpace ι
  have : SigmaFinite P := .of_trim (ℱ.le ⊥)
  have hρ : IsLocalizingSequence ℱ (fun (n : ℕ) ↦ leastGE (fun t ω ↦ ‖X t ω‖) n) P :=
    hX.isLocalizingSequence_leastGE_norm hb Nat.mono_cast tendsto_natCast_atTop_atTop
  refine hρ.hasLocallyIntegrableSup_of_eNorm_le (hasStronglyMeasurableSupProcess_iff.2 <|
    hX.stronglyMeasurable_uncurry_biSup_eNorm_le P) (a := fun n ↦ ENNReal.ofReal n)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun n ↦ ae_of_all _ fun ω s hs ↦ ?_)
    fun n t ↦ (hint t _ ((hρ.isStoppingTime n).min_const t) fun _ ↦
      min_le_right _ _).hasFiniteIntegral
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)).le

end MeasureTheory
