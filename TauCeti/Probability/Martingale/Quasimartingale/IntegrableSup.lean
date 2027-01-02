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

Let `X` be a quasimartingale with càdlàg paths and let the level time `τ n` be the infimum of the
times at which the norm of `X` exceeds `n`, equal to `⊤` if there is no such time. Then `‖X‖` is at
most `n` strictly before `τ n`, and the value of `X` at `τ n`, cut off at `t`, is integrable
(`MeasureTheory.StronglyAdapted.ae_iSup_eNorm_stoppedProcess_le_and_lintegral_le`). So the running
supremum of `X` is locally integrable, although the size of the jump at the level time is not
controlled by `n`.

## Main statements

* `TauCeti.IsQuasimartingale.hasLocallyIntegrableSup`: a càdlàg quasimartingale has locally
  integrable supremum.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §10.

## Provenance

The statement and the localization by the level times of the norm are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/Decomposition.lean` by Rémy Degenne, declaration
`IsQuasimartingale.hasLocallyIntegrableSup`. There the values lie in a Hilbert space and the
supremum is that of `‖X - X ⊥‖`; here they lie in a normed space, the supremum is that of `‖X‖`, and
the measure need only be σ-finite on the initial σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace TauCeti.IsQuasimartingale

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [SigmaFinite (P.trim (𝓕.le ⊥))] [𝓕.IsRightContinuous] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : ι → Ω → F}

/-- A quasimartingale with càdlàg paths and values in a normed space has locally integrable
supremum, for a measure σ-finite on the initial σ-algebra and a right-continuous filtration. -/
theorem hasLocallyIntegrableSup (hX : IsQuasimartingale 𝓕 X P) (hXc : ∀ ω, IsCadlag (X · ω)) :
    HasLocallyIntegrableSup X 𝓕 P := by
  have hXa : StronglyAdapted 𝓕 X := hX.stronglyAdapted
  have hτ : IsLocalizingSequence 𝓕
      (fun (n : ℕ) ω ↦ Function.hittingAfter (fun t ↦ ‖X t ω‖) (Ioi (n : ℝ)) ⊥) P :=
    hXa.isLocalizingSequence_hittingAfter_norm_Ioi hXc Nat.mono_cast
      tendsto_natCast_atTop_atTop ⊥
  -- The initial spanning sets of the measure make the deterministic level integrable.
  set A : ℕ → Set Ω := spanningSets (P.trim (𝓕.le ⊥))
  have hA (k : ℕ) : MeasurableSet[𝓕 ⊥] (A k) := measurableSet_spanningSets _ k
  have hAfin (k : ℕ) : P (A k) < ∞ :=
    (trim_measurableSet_eq (𝓕.le ⊥) (hA k)).symm.trans_lt (measure_spanningSets_lt_top _ k)
  refine hasLocallyIntegrableSup_iff.2 <| hτ.locally_of_indicator hA (monotone_spanningSets _)
    (.of_forall fun ω ↦ (eventually_ge_atTop _).mono fun k hk ↦
      monotone_spanningSets _ hk (mem_spanningSetsIndex _ ω)) fun n ↦ ?_
  set τ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (fun t ↦ ‖X t ω‖) (Ioi (n : ℝ)) ⊥
  have hrc (ω : Ω) : IsRightContinuous (X · ω) := (hXc ω).isRightContinuous
  have hZ : StronglyAdapted 𝓕 (stopIndicator τ X) :=
    hXa.stopIndicator hrc (hτ.isStoppingTime n)
  have hsm : HasStronglyMeasurableSupProcess (stopIndicator τ X) :=
    hasStronglyMeasurableSupProcess_iff.2 <|
      hZ.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  refine .of_lintegral_biSup_lt_top (hsm.indicator (𝓕.le ⊥ _ (hA n))) fun t ↦ ?_
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  -- Strictly before the level time the norm is at most `n`.
  have hbound (ω : Ω) (s : ι) (hs : (s : WithTop ι) < τ ω) : ‖X s ω‖ₑ ≤ (n : ℝ≥0∞) := by
    have h : ‖X s ω‖ ≤ n := not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le hs)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_natCast n)
  obtain ⟨hsup, hint, -⟩ := hXa.ae_iSup_eNorm_stoppedProcess_le_and_lintegral_le
    (fun s _ ↦ hX.integrable s) hC (hτ.isStoppingTime n)
    (.of_forall fun ω ↦ continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)) (.of_forall hbound)
  have hle : ∀ᵐ ω ∂P, ⨆ s ≤ t, ‖(A n).indicator (stopIndicator τ X s) ω‖ₑ ≤
      (A n).indicator (fun ω ↦ n + ‖stoppedValue X (fun ω ↦ min (τ ω) t) ω‖ₑ) ω := by
    filter_upwards [hsup] with ω hω
    refine iSup₂_le fun s hs ↦ ?_
    by_cases hωA : ω ∈ A n
    swap
    · simp [hωA]
    rw [indicator_of_mem hωA, indicator_of_mem hωA, stopIndicator_eq_indicator]
    exact (eNorm_indicator_le_eNorm_self _ _).trans <|
      (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖MeasureTheory.stoppedProcess X τ s ω‖ₑ) s hs).trans hω
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_indicator (𝓕.le ⊥ _ (hA n)), lintegral_add_left measurable_const,
    setLIntegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (hAfin n),
    hint.integrableOn.hasFiniteIntegral⟩

end TauCeti.IsQuasimartingale
