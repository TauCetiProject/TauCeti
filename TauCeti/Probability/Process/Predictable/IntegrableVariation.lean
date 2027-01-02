/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Predictable.Time
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Process.FiniteVariation.Localization
import TauCeti.Probability.Process.Foretellable.Predictable
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Predictable.Variation
import TauCeti.Probability.Process.StopIndicator

/-!
# A predictable process of finite variation has locally integrable variation

Let `X` be a predictable process of finite variation (`TauCeti.HasFiniteVariation`): its paths are
right-continuous and have locally bounded variation. For a right-continuous filtration, which need
not be complete, and a measure which is σ-finite on the initial σ-algebra, `X` has locally
integrable variation (`TauCeti.HasLocallyIntegrableVariation`). No integrability of `X` is assumed.

A process which is merely adapted can jump by an arbitrarily large amount without warning, so its
variation cannot be bounded by stopping. A predictable process can be stopped just before it does:
the first time `τ` at which the variation reaches a level `n` is a predictable time, hence announced
by stopping times `σ < τ`, and the variation up to `σ` is at most `n`.

## Main statements

* `MeasureTheory.IsStronglyPredictable.isPredictableTime_leastGE_eVariationOn`: the first time at
  which the variation reaches a level is a predictable time.
* `MeasureTheory.IsStronglyPredictable.hasLocallyIntegrableVariation`

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Lemma I.3.10.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, Chapter VII.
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
  have heq : {p : ι × Ω | leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) r p.2 ≤ p.1} =
      {p | r ≤ eVariationOn (X · p.2) (Iic p.1)} := by
    ext p
    exact (Monotone.hittingAfter_le_iff
      (fun _ _ hst ↦ eVariationOn.mono _ (Iic_subset_Iic.2 hst))
      (hv.isRightContinuous_eVariationOn_Iic p.2) isClosed_Ici (IsUpperSet.Ici r)).trans
        (and_iff_right bot_le)
  rw [isPredictableTime_iff, heq]
  exact measurableSet_le measurable_const hV.measurable

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- The variation of a predictable process of finite variation is at most `n` up to a time which
announces the first time at which it reaches `n`. -/
private theorem eVariationOn_Iic_le_of_le_announces {ω : Ω} {n : ℕ} {σ : ℕ → WithTop ι}
    (h : TauCeti.Announces σ (leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n ω))
    {k : ℕ} {t : ι} (ht : (t : WithTop ι) ≤ σ k) : eVariationOn (X · ω) (Iic t) ≤ n := by
  rcases eq_bot_or_bot_lt t with rfl | ht0
  · rw [Iic_bot, eVariationOn.subsingleton _ subsingleton_singleton]
    exact zero_le
  have h0 := (WithTop.coe_lt_coe.2 ht0).trans_le (ht.trans (h.le k))
  exact (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le (ht.trans_lt (h.lt h0 k)))).le

/-- For a finite measure, if stopping times `σ k` announce `τ`, then the measure of the event that
`σ k` is before a time `T` while `τ` is after `T` tends to `0`. -/
private theorem tendsto_measure_lt_and_lt [IsFiniteMeasure P] {τ : Ω → WithTop ι}
    {σ : ℕ → Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hσ : ∀ k, IsStoppingTime 𝓕 (σ k))
    (h : ∀ᵐ ω ∂P, TauCeti.Announces (σ · ω) (τ ω)) (T : ι) :
    Tendsto (fun k ↦ P {ω | σ k ω < T ∧ (T : WithTop ι) < τ ω}) atTop (𝓝 0) := by
  simpa only [compl_compl] using tendsto_measure_compl_of_ae_eventually_mem
    (G := fun k ↦ {ω | σ k ω < T ∧ (T : WithTop ι) < τ ω}ᶜ)
    (.of_forall fun k ↦ ((𝓕.le _ _ ((hσ k).measurableSet_lt T)).inter
      (𝓕.le _ _ (hτ.measurableSet_gt T))).compl.nullMeasurableSet)
    (h.mono fun ω h ↦ by
      by_cases hω : (T : WithTop ι) < τ ω
      · filter_upwards [h.eventually_le hω] with k hk hmem using hmem.1.not_ge hk
      · exact .of_forall fun _ hmem ↦ hω hmem.2)

/-- For every time `T` there is a time `T'` such that every stopping time `σ` can be modified into
a stopping time `ρ` which is at most `T` only where `σ` is before `T'`, and which differs from `σ`
only where `σ` is after all times. If `T` is not the greatest time, `T'` is any later time and `ρ`
is `σ`. If it is, `T' = T` and `ρ` is `⊤` where `σ` has reached `T`. -/
private theorem exists_time_forall_exists_isStoppingTime (𝓕 : Filtration ι mΩ) (T : ι) :
    ∃ T' : ι, ∀ σ : Ω → WithTop ι, IsStoppingTime 𝓕 σ → ∃ ρ : Ω → WithTop ι,
      IsStoppingTime 𝓕 ρ ∧ (∀ ω, ρ ω ≤ T → σ ω < T') ∧
        ∀ ω, ρ ω = σ ω ∨ ∀ t : ι, (t : WithTop ι) ≤ σ ω := by
  by_cases hmax : IsMax T
  swap
  · obtain ⟨T', hlt⟩ := not_isMax_iff.1 hmax
    exact ⟨T', fun σ hσ ↦
      ⟨σ, hσ, fun ω h ↦ h.trans_lt (WithTop.coe_lt_coe.2 hlt), fun _ ↦ .inl rfl⟩⟩
  refine ⟨T, fun σ hσ ↦ ⟨fun ω ↦ if σ ω < T then σ ω else ⊤, fun t ↦ ?_, fun ω h ↦ ?_, fun ω ↦ ?_⟩⟩
  · have hset : {ω | (if σ ω < T then σ ω else ⊤) ≤ (t : WithTop ι)} =
        {ω | σ ω ≤ t} ∩ {ω | σ ω < T} := by
      ext ω
      by_cases h : σ ω < T <;> simp [h]
    rw [hset]
    rcases lt_or_ge t T with ht | ht
    · have hsub : {ω | σ ω ≤ t} ⊆ {ω | σ ω < T} := fun ω (h : σ ω ≤ t) ↦
        h.trans_lt (WithTop.coe_lt_coe.2 ht)
      rw [inter_eq_left.2 hsub]
      exact hσ t
    · exact (hσ t).inter (𝓕.mono ht _ (hσ.measurableSet_lt T))
  · by_contra hc
    simp [hc] at h
  · by_cases h : σ ω < T
    · exact .inl (ite_eq_left h)
    exact .inr fun t ↦ (WithTop.coe_le_coe.2 (le_of_not_gt hmax.not_lt)).trans (not_lt.1 h)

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
  obtain ⟨T', hT'⟩ := exists_time_forall_exists_isStoppingTime 𝓕 T
  have hδ2 : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := ((hτ.toIsPreLocalizingSequence.tendsto_measure_le T').eventually
    (ge_mem_nhds hδ2)).exists
  obtain ⟨σ, hσ, hann⟩ :=
    ((hX.isPredictableTime_leastGE_eVariationOn hv n).isForetellable (P := P)).exists_announces
  obtain ⟨k, hk⟩ := ((tendsto_measure_lt_and_lt (hτ.isStoppingTime n) hσ hann T').eventually
    (ge_mem_nhds hδ2)).exists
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
