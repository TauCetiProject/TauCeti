/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Predictable.Time
import TauCeti.Probability.Process.FiniteVariation.Localization
import TauCeti.Probability.Process.Foretellable.Predictable
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.Predictable.Variation

/-!
# A predictable process of finite variation has locally integrable variation

Let `X` be a predictable process of finite variation (`TauCeti.HasFiniteVariation`): its paths are
right-continuous and have locally bounded variation. For a right-continuous filtration, which need
not be complete, and a measure which is σ-finite on the initial σ-algebra, `X` has locally
integrable variation (`TauCeti.HasLocallyIntegrableVariation`). No integrability of `X` is assumed.

A process which is merely adapted can jump by an arbitrarily large amount without warning, so its
variation cannot be bounded by stopping. A predictable process can be stopped just before it does:
the first time `τ` at which the variation reaches a level `n` is a predictable time. Hence there are
stopping times `σ k` which, almost surely, announce `τ`: on the event `{⊥ < τ}` they lie strictly
before `τ`, and then the variation up to `σ k` is at most `n`.

## Main statements

* `MeasureTheory.IsStronglyPredictable.isPredictableTime_leastGE_eVariationOn`: the first time at
  which the variation reaches a level is a predictable time.
* `MeasureTheory.IsStronglyPredictable.hasLocallyIntegrableVariation`

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Lemma I.3.10.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, Chapter VII.

## Provenance

That a predictable process of finite variation has locally integrable variation is also formalized
in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/PredictableLocallyIntegrable.lean` by Rémy Degenne, declaration
`IsStronglyPredictable.hasLocallyIntegrableVariation`, for a filtration satisfying the usual
conditions. The plan of the proof is the same: the first time at which the variation reaches a level
is predictable, and one stops at a time of an announcing sequence chosen outside an event of small
measure. No code was copied. The proof there combines these times by the Borel–Cantelli lemma,
while the proof here applies `IsStable.locally_of_forall_exists_measure_le` to the finite measure
`P.toFinite`, and needs no completeness of the filtration.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory.IsStronglyPredictable

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  {P : Measure Ω} [PseudoEMetricSpace E] {X : ι → Ω → E}

/-- For a predictable process of finite variation, the first time at which the variation of the path
reaches a level `r` is a predictable time. -/
theorem isPredictableTime_leastGE_eVariationOn (hX : IsStronglyPredictable 𝓕 X)
    (hv : HasFiniteVariation X) (r : ℝ≥0∞) :
    IsPredictableTime 𝓕 (leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) r) := by
  have hV : IsStronglyPredictable 𝓕 fun t ω ↦ eVariationOn (X · ω) (Iic t) := by
    simpa only [Icc_bot] using hX.eVariationOn_Icc (a := ⊥)
      fun ω ↦ (hv.isRightContinuous ω).isRightContinuousOn
  exact isPredictableTime_hittingAfter_of_monotone hV.measurable
    (fun _ _ _ hst ↦ eVariationOn.mono _ (Iic_subset_Iic.2 hst))
    hv.isRightContinuous_eVariationOn_Iic isClosed_Ici (IsUpperSet.Ici r) (.bot 𝓕)

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- The variation of a predictable process of finite variation is at most `n` up to a time which
announces the first time at which it reaches `n`. -/
private theorem eVariationOn_Iic_le_of_le_announces {ω : Ω} {n : ℕ} {σ : ℕ → WithTop ι}
    (h : TauCeti.Announces σ (leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n ω))
    {k : ℕ} {t : ι} (ht : (t : WithTop ι) ≤ σ k) : eVariationOn (X · ω) (Iic t) ≤ n := by
  rcases eq_bot_or_bot_lt t with rfl | ht0
  · rw [Iic_bot, eVariationOn.subsingleton _ subsingleton_singleton]
    exact zero_le
  exact (not_le.1 (h.notMem_of_le bot_le ht0 ht)).le

/-- For a finite measure, a predictable process of finite variation can be stopped, outside an event
of arbitrarily small measure up to a given time, so that its total variation is almost surely
bounded by a constant. -/
private theorem exists_isStoppingTime_measure_le_and_eVariationOn_le [Zero E] [IsFiniteMeasure P]
    [𝓕.IsRightContinuous] (hX : IsStronglyPredictable 𝓕 X) (hv : HasFiniteVariation X) (T : ι)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ δ ∧
      ∃ n : ℕ, ∀ᵐ ω ∂P, eVariationOn (stopIndicator ρ X · ω) univ ≤ n := by
  borelize ι
  set τ : ℕ → Ω → WithTop ι := fun n ↦ leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n
  have hτ : IsLocalizingSequence 𝓕 τ P :=
    hX.stronglyAdapted.isLocalizingSequence_leastGE_eVariationOn hv P
  obtain ⟨T', hT'⟩ := 𝓕.exists_forall_exists_isStoppingTime_lt_of_le T
  have hδ2 : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := ((hτ.toIsPreLocalizingSequence.tendsto_measure_le T').eventually
    (ge_mem_nhds hδ2)).exists
  obtain ⟨σ, hσ, hann⟩ :=
    ((hX.isPredictableTime_leastGE_eVariationOn hv n).isForetellable (P := P)).exists_announces
  obtain ⟨k, hk⟩ := (((hτ.isStoppingTime n).tendsto_measure_lt_and_lt_of_announces hσ hann
    T').eventually (ge_mem_nhds hδ2)).exists
  obtain ⟨ρ, hρ, hρT, hρσ⟩ := hT' (σ k) (hσ k)
  refine ⟨ρ, hρ, ?_, n, hann.mono fun ω h ↦ ?_⟩
  · calc P {ω | ρ ω ≤ T}
        ≤ P ({ω | τ n ω ≤ T'} ∪ {ω | σ k ω < T' ∧ (T' : WithTop ι) < τ n ω}) :=
          measure_mono fun ω h ↦ (le_or_gt (τ n ω) T').imp id fun h' ↦ ⟨hρT ω h, h'⟩
      _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hn hk)
      _ = δ := ENNReal.add_halves δ
  refine (eVariationOn_stopIndicator_univ_le_biSup _ _ ω).trans (iSup₂_le fun t ht ↦ ?_)
  refine eVariationOn_Iic_le_of_le_announces h (k := k) ?_
  rcases hρσ ω with heq | htop
  · exact heq ▸ ht
  · exact htop t

/-- **A predictable process of finite variation has locally integrable variation.** The filtration
is right-continuous and the measure is σ-finite on the initial σ-algebra. No integrability of the
process is assumed. -/
theorem hasLocallyIntegrableVariation [Zero E] [SigmaFinite (P.trim (𝓕.le ⊥))]
    [𝓕.IsRightContinuous] (hX : IsStronglyPredictable 𝓕 X) (hv : HasFiniteVariation X) :
    HasLocallyIntegrableVariation X 𝓕 P := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  -- Localize a deterministic bound for a finite measure with the same null sets as `P`.
  have hQ : Locally (fun Y ↦ ∃ n : ℕ, ∀ᵐ ω ∂P.toFinite, eVariationOn (Y · ω) univ ≤ n)
      𝓕 X P.toFinite := by
    refine IsStable.locally_of_forall_exists_measure_le (fun Y ⟨n, hn⟩ τ _ ↦ ?_)
      fun T _ hδ ↦ hX.exists_isStoppingTime_measure_le_and_eVariationOn_le hv T hδ
    refine ⟨n, hn.mono fun ω h ↦ ?_⟩
    rw [← stopIndicator_def]
    exact (eVariationOn_stopIndicator_le τ Y ω isLowerSet_univ).trans h
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hQ
  choose n hn using h
  have hτP : IsLocalizingSequence 𝓕 τ P := hτ.mono_ac (absolutelyContinuous_toFinite P)
  have hfin := hτP.locally_lintegral_eVariationOn_lt_top_of_le (X := X) (r := fun k ↦ n k)
    (C := 0) (fun k ↦ ENNReal.natCast_ne_top _) (fun _ ↦ by simp) fun k ↦ by
      filter_upwards [(absolutelyContinuous_toFinite P).ae_le (hn k)] with ω h using by simpa
  exact hv.hasLocallyIntegrableVariation_iff_locally_lintegral_eVariationOn_lt_top.2 hfin

end MeasureTheory.IsStronglyPredictable
