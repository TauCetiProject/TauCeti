/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.Quasimartingale.StoppedValue
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.SupremumProcess

/-!
# Quasimartingales have locally integrable supremum

A quasimartingale with càdlàg paths is bounded by `n` strictly before the first time at which its
norm exceeds `n`, and its value at that time, cut off at `t`, is integrable
(`MeasureTheory.StronglyAdapted.ae_iSup_eNorm_stoppedProcess_le_and_lintegral_le`). So its running
supremum is locally integrable, although the size of the jump at the level time is not controlled
by `n`.

## Main statements

* `TauCeti.IsQuasimartingale.hasLocallyIntegrableSup`: a càdlàg quasimartingale has locally
  integrable supremum.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §10.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace TauCeti.IsQuasimartingale

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}

/-- A quasimartingale with càdlàg paths and values in a normed space has locally integrable
supremum, for a finite measure and a right-continuous filtration. -/
theorem hasLocallyIntegrableSup (hX : IsQuasimartingale 𝓕 X P) (hXc : ∀ ω, IsCadlag (X · ω)) :
    HasLocallyIntegrableSup X 𝓕 P := by
  have hXa : StronglyAdapted 𝓕 X := hX.stronglyAdapted
  have hτ : IsLocalizingSequence 𝓕
      (fun (n : ℕ) ω ↦ Function.hittingAfter (fun t ↦ ‖X t ω‖) (Ioi (n : ℝ)) ⊥) P :=
    hXa.isLocalizingSequence_hittingAfter_norm_Ioi hXc Nat.mono_cast
      tendsto_natCast_atTop_atTop ⊥
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2 ⟨_, hτ, fun n ↦ ?_⟩)
  set τ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (fun t ↦ ‖X t ω‖) (Ioi (n : ℝ)) ⊥
  have hrc (ω : Ω) : IsRightContinuous (X · ω) := (hXc ω).isRightContinuous
  have hZ : StronglyAdapted 𝓕 (stopIndicator τ X) :=
    hXa.stopIndicator hrc (hτ.isStoppingTime n)
  have hsm : HasStronglyMeasurableSupProcess (stopIndicator τ X) :=
    hasStronglyMeasurableSupProcess_iff.2 <|
      hZ.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  refine .of_lintegral_biSup_lt_top hsm fun t ↦ ?_
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  -- Strictly before the level time the norm is at most `n`.
  have hbound (ω : Ω) (s : ι) (hs : (s : WithTop ι) < τ ω) : ‖X s ω‖ₑ ≤ (n : ℝ≥0∞) := by
    have h : ‖X s ω‖ ≤ n := not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le hs)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_natCast n)
  obtain ⟨hsup, -, hlt⟩ := hXa.ae_iSup_eNorm_stoppedProcess_le_and_lintegral_le
    (fun s _ ↦ hX.integrable s) hC (hτ.isStoppingTime n)
    (.of_forall fun ω ↦ continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)) (.of_forall hbound)
  refine (lintegral_mono_ae (hsup.mono fun ω hω ↦ le_trans
    (iSup₂_mono fun s _ ↦ ?_) hω)).trans_lt (hlt.trans_lt ?_)
  · rw [stopIndicator_eq_indicator]
    exact eNorm_indicator_le_eNorm_self _ _
  · exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top P _),
        ENNReal.ofReal_lt_top⟩

end TauCeti.IsQuasimartingale
