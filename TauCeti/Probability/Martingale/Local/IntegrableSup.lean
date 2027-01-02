/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.ClassD
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.IntegrableSup.Criteria
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.Order.Cadlag

/-!
# A local martingale has locally integrable supremum

For a filtration on which the measure is σ-finite, a local martingale with values in a Banach space
has locally integrable supremum (`TauCeti.HasLocallyIntegrableSup`). The filtration need be neither
right-continuous nor complete, and nothing is asked of the local martingale besides being one.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup`

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.
* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter III.

## Provenance

A local martingale having locally integrable supremum is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, where it is used in
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne.
No code was copied.
-/

public section

open Filter MeasureTheory TauCeti
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {M : ι → Ω → E}

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] in
/-- Let `σ` be a localizing sequence along which the stopped processes `M^{σ k}` are adapted with
càdlàg paths. Stopping also when the running supremum of the norm of `M^{σ k}` reaches `k` gives
again a localizing sequence, although the paths of `M` itself need not be càdlàg. -/
private theorem isLocalizingSequence_inf_leastGE_biSup_enorm {σ : ℕ → Ω → WithTop ι}
    (hσ : IsLocalizingSequence 𝓕 σ P) (hYa : ∀ k, StronglyAdapted 𝓕 (stopIndicator (σ k) M))
    (hYc : ∀ k ω, IsCadlag (stopIndicator (σ k) M · ω)) :
    IsLocalizingSequence 𝓕 (fun k : ℕ ↦
      σ k ⊓ leastGE (fun t ω ↦ ⨆ s ≤ t, ‖stopIndicator (σ k) M s ω‖ₑ) k) P := by
  set τ : ℕ → Ω → WithTop ι := fun k ↦
    leastGE (fun t ω ↦ ⨆ s ≤ t, ‖stopIndicator (σ k) M s ω‖ₑ) k
  have hloc (k : ℕ) := (hYa k).isLocalizingSequence_leastGE_biSup_enorm (hYc k) P
  have hhit (k n : ℕ) (ω : Ω) (t : ι) :
      leastGE (fun t ω ↦ ⨆ s ≤ t, ‖stopIndicator (σ k) M s ω‖ₑ) n ω ≤ t ↔
        (n : ℝ≥0∞) ≤ ⨆ s ≤ t, ‖stopIndicator (σ k) M s ω‖ₑ :=
    (Monotone.hittingAfter_le_iff (fun _ _ h ↦ biSup_mono fun _ hr ↦ le_trans hr h)
      (((hYc k ω).isRightContinuous.continuous_comp continuous_eNorm).biSup_le)
      isClosed_Ici (IsUpperSet.Ici _)).trans (and_iff_right bot_le)
  -- Before `σ k`, the stopped processes have the same running supremum.
  have hsup (ω : Ω) (k l : ℕ) (hkl : σ k ω ≤ σ l ω) (t : ι) (ht : (t : WithTop ι) < σ k ω) :
      ⨆ s ≤ t, ‖stopIndicator (σ k) M s ω‖ₑ = ⨆ s ≤ t, ‖stopIndicator (σ l) M s ω‖ₑ :=
    iSup_congr fun s ↦ iSup_congr fun hs ↦ by
      have h := (WithTop.coe_le_coe.2 hs).trans_lt ht
      rw [stopIndicator_apply_of_lt h, stopIndicator_apply_of_lt (h.trans_le hkl)]
  refine
    { isStoppingTime := fun k ↦ (hσ.isStoppingTime k).min ((hloc k).isStoppingTime k)
      mono := ?mono
      tendsto_top := ?tendsto }
  case mono =>
    filter_upwards [hσ.mono] with ω hmono k l hkl
    refine le_inf (inf_le_left.trans (hmono hkl)) (not_lt.1 fun h ↦ ?_)
    change τ l ω < σ k ω ⊓ τ k ω at h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (h.trans_le le_top).ne
    rw [← ht, lt_inf_iff] at h
    have hl := (hhit l l ω t).1 ht.ge
    rw [← hsup ω k l (hmono hkl) t h.1] at hl
    exact h.2.not_ge ((hhit k k ω t).2 ((Nat.cast_le.2 hkl).trans hl))
  filter_upwards [hσ.tendsto_top, hσ.mono, ae_all_iff.2 fun k ↦ (hloc k).tendsto_top]
    with ω htop hmono hY
  refine (WithTop.tendsto_nhds_top_iff _).2 fun T ↦ ?_
  have hσT := (WithTop.tendsto_nhds_top_iff _).1 htop T
  obtain ⟨K, hK⟩ := hσT.exists
  obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 (hY K) T).exists
  filter_upwards [hσT, eventually_ge_atTop K, eventually_ge_atTop n] with k hk hkK hkn
  refine lt_inf_iff.2 ⟨hk, not_le.1 fun h ↦ hn.not_ge ((hhit K n ω T).2 ?_)⟩
  rw [hsup ω K k (hmono hkK) T hK]
  exact (Nat.cast_le.2 hkn).trans ((hhit k k ω T).1 h)

variable [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration P 𝓕]

/-- For a filtration on which the measure is σ-finite, a local martingale with values in a Banach
space has locally integrable supremum. The filtration need not be right-continuous. -/
theorem IsLocalMartingale.hasLocallyIntegrableSup (hM : IsLocalMartingale M 𝓕 P) :
    HasLocallyIntegrableSup M 𝓕 P := by
  obtain ⟨σ, hσ, hY⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hM)
  have hYa (k : ℕ) := (hY k).1.stronglyAdapted
  have hρ := isLocalizingSequence_inf_leastGE_biSup_enorm hσ hYa fun k ↦ (hY k).2
  have hτ (k : ℕ) := ((hYa k).isLocalizingSequence_leastGE_biSup_enorm (hY k).2 P).isStoppingTime k
  refine hρ.hasLocallyIntegrableSup_of_norm_le (fun k ↦ ?_) (fun k ↦ k) fun k T ↦ ?_
  all_goals rw [inf_comm, ← stopIndicator_stopIndicator]
  · have hrc (ω : Ω) := ((hY k).2 ω).isRightContinuous
    exact hasStronglyMeasurableSupProcess_iff.2 <| ((hYa k).stopIndicator hrc
      (hτ k)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  -- Class DL is set up for the Borel σ-algebra of the time set, on which integrability does not
  -- depend.
  let : MeasurableSpace ι := borel ι
  have : BorelSpace ι := ⟨rfl⟩
  have hint := ((hY k).1.isClassDL_of_ae_isRightContinuous
    (ae_of_all _ fun ω ↦ ((hY k).2 ω).isRightContinuous)).integrable_stoppedValue
    ((hτ k).min_const T) fun _ ↦ min_le_right _ _
  exact ⟨_, hint.norm, ae_of_all _ fun ω s hs ↦ norm_stopIndicator_le_add_norm_stoppedValue_min
    (Nat.cast_nonneg k) (fun _ h ↦ (norm_lt_of_lt_leastGE_biSup_enorm h).le) hs⟩

end ProbabilityTheory
