/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StoppedProcessBefore
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.Order.Cadlag

/-!
# Criteria for a locally integrable supremum

Let `X` be a strongly adapted process with càdlàg paths. The first times `τ n` at which its running
supremum `⨆ s ≤ t, ‖X s ω‖ₑ` reaches the level `n` form a localizing sequence, for every filtration.
Before `τ n` the process is bounded by `n`, so the supremum of the process stopped at `τ n` is
controlled by what happens at the time `τ n` itself. This gives two criteria for a locally
integrable supremum (`TauCeti.HasLocallyIntegrableSup`):

* it is enough that the values of `X` at bounded stopping times are integrable;
* if the jumps of `X` are almost surely bounded, then `X - X ⊥` has locally integrable supremum.

In both, the measure is σ-finite on the initial σ-algebra `𝓕 ⊥`, in particular a finite measure.
No other condition is put on the filtration.

## Main statements

* `MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_biSup_enorm`
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue`
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_sub_bot_of_jump_le`
* `ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_norm_le`: the localization
  argument shared by such criteria.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `P` be σ-finite on the initial σ-algebra and let `τ` be a localizing sequence such that the
running supremum of each stopped process is strongly measurable. Suppose that, up to each time `T`,
the process stopped at `τ n` is almost surely bounded by a constant plus an integrable random
variable. Then the process has locally integrable supremum. The constants need not be integrable. -/
theorem ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_norm_le
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι]
    {𝓕 : Filtration ι mΩ} [SigmaFinite (P.trim (𝓕.le ⊥))] [NormedAddCommGroup E]
    {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence 𝓕 τ P) {X : ι → Ω → E}
    (hX : ∀ n, HasStronglyMeasurableSupProcess (stopIndicator (τ n) X)) (c : ℕ → ℝ)
    (h : ∀ n T, ∃ g : Ω → ℝ, Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ s ≤ T, ‖stopIndicator (τ n) X s ω‖ ≤ c n + g ω) :
    HasLocallyIntegrableSup X 𝓕 P := by
  -- Localize also on events of the initial σ-algebra of finite measure.
  set A := spanningSets (P.trim (𝓕.le ⊥))
  have hA (n : ℕ) : MeasurableSet[𝓕 ⊥] (A n) := measurableSet_spanningSets _ n
  refine hasLocallyIntegrableSup_iff.2 (hτ.locally_of_indicator hA (monotone_spanningSets _)
    (ae_of_all _ (eventually_mem_spanningSets _)) fun n ↦ ?_)
  refine .of_lintegral_biSup_lt_top ((hX n).indicator (𝓕.le ⊥ _ (hA n))) fun T ↦ ?_
  obtain ⟨g, hg, hle⟩ := h n T
  have hbound : Integrable ((A n).indicator (fun _ ↦ c n) + g) P :=
    ((integrableOn_const (measure_spanningSets_trim_lt_top (𝓕.le ⊥) P n).ne).integrable_indicator
      (𝓕.le ⊥ _ (hA n))).add hg
  refine (lintegral_mono_ae ?_).trans_lt hbound.hasFiniteIntegral
  filter_upwards [hle] with ω hω
  refine iSup₂_le fun s hs ↦ eNorm_le_iff_norm_le.2 ?_
  by_cases hωA : ω ∈ A n
  · simp only [indicator_of_mem hωA, Pi.add_apply]
    exact (hω s hs).trans (le_abs_self _)
  · simp [indicator_of_notMem hωA]

namespace MeasureTheory

variable [ConditionallyCompleteLinearOrderBot ι]

/-- Strictly before the first time at which the running supremum of the norm of a process reaches
the level `n`, the norm of the process is less than `n`. -/
theorem norm_lt_of_lt_leastGE_biSup_enorm [SeminormedAddGroup E] {X : ι → Ω → E} {ω : Ω} {n : ℕ}
    {s : ι} (h : (s : WithTop ι) < leastGE (fun t ω ↦ ⨆ r ≤ t, ‖X r ω‖ₑ) n ω) : ‖X s ω‖ < n := by
  have hs : ¬ (n : ℝ≥0∞) ≤ ⨆ r ≤ s, ‖X r ω‖ₑ := Function.notMem_of_lt_hittingAfter bot_le h
  have hsup : ‖X s ω‖ₑ ≤ ⨆ r ≤ s, ‖X r ω‖ₑ := le_iSup₂_of_le s le_rfl le_rfl
  have hlt : ‖X s ω‖ₑ < n := hsup.trans_lt (not_le.1 hs)
  rwa [← ofReal_norm, ENNReal.ofReal_lt_natCast] at hlt
  rintro rfl
  simp at hlt

namespace StronglyAdapted

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- For a strongly adapted process with càdlàg paths, the first times at which the running supremum
of its norm reaches the levels `n` form a localizing sequence. No condition on the filtration is
needed. -/
theorem isLocalizingSequence_leastGE_biSup_enorm [SeminormedAddGroup E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ leastGE (fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) n) P := by
  borelize ι
  have hrc (ω : Ω) : IsRightContinuous fun t ↦ ‖X t ω‖ₑ :=
    (hc ω).isRightContinuous.continuous_comp continuous_eNorm
  refine Adapted.isLocalizingSequence_hittingAfter_Ici
    (A := fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ)
    (Adapted.isProgressive_biSup_le_of_isRightContinuous (fun t ↦ (hX t).eNorm) hrc).adapted
    (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.1 (hrc ω).biSup_le)
    (fun ω s t hst ↦ biSup_mono fun r hr ↦ le_trans hr hst) P
    (.of_forall fun ω t ↦ ?_) ENNReal.tendsto_nat_nhds_top Nat.mono_cast ⊥
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_image_of_isCadlag_of_isCompact (hc ω) (isCompact_Icc (a := ⊥) (b := t)))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun s hs ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ (mem_image_of_mem _ ⟨bot_le, hs⟩))

variable [MeasurableSpace ι] [OpensMeasurableSpace ι] [SigmaFinite (P.trim (𝓕.le ⊥))]

/-- A strongly adapted process with càdlàg paths whose values at bounded stopping times are
integrable has locally integrable supremum. The measure is σ-finite on `𝓕 ⊥`, and no condition on
the filtration is needed. -/
theorem hasLocallyIntegrableSup_of_integrable_stoppedValue [NormedAddCommGroup E]
    {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω))
    (hint : ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  have hτ := hX.isLocalizingSequence_leastGE_biSup_enorm hc P
  refine hτ.hasLocallyIntegrableSup_of_norm_le (fun n ↦ ?_) (fun n ↦ n) fun n T ↦
    ⟨_, (hint _ T ((hτ.isStoppingTime n).min_const T) fun _ ↦ min_le_right _ _).norm,
      ae_of_all _ fun ω s hs ↦ norm_stopIndicator_le_add_norm_stoppedValue_min n.cast_nonneg
        (fun _ h ↦ (norm_lt_of_lt_leastGE_biSup_enorm h).le) hs⟩
  have hrc (ω : Ω) := (hc ω).isRightContinuous
  exact hasStronglyMeasurableSupProcess_iff.2 <| (hX.stopIndicator hrc
    (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
      fun ω ↦ (hrc ω).stopIndicator

/-- Let `X` be a strongly adapted process with càdlàg paths whose jumps are almost surely bounded by
a constant. Then `X - X ⊥` has locally integrable supremum. The initial value `X ⊥` need not be
integrable. The measure is σ-finite on `𝓕 ⊥`, and no condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_sub_bot_of_jump_le [NormedAddCommGroup E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  set Y : ι → Ω → E := X - fun _ ↦ X ⊥
  have hY : StronglyAdapted 𝓕 Y := fun t ↦ (hX t).sub ((hX ⊥).mono (𝓕.mono bot_le))
  have hYc (ω : Ω) : IsCadlag (Y · ω) := (hc ω).sub .const
  have hrc (ω : Ω) := (hYc ω).isRightContinuous
  -- `X` and `X - X ⊥` have the same jumps.
  have hYjump (t : ι) (ω : Ω) : Y t ω - leftLimProcess Y t ω = X t ω - leftLimProcess X t ω := by
    have h : leftLimProcess Y t ω = leftLimProcess X t ω - X ⊥ ω := by
      have hbot : ∃ l, Tendsto (fun _ : ι ↦ X ⊥ ω) (𝓝[<] t) (𝓝 l) := ⟨_, tendsto_const_nhds⟩
      rw [show Y = X - fun _ ↦ X ⊥ from rfl,
        leftLimProcess_sub (Y := fun _ ↦ X ⊥) ((hc ω).tendsto_nhdsLT t) hbot,
        leftLimProcess_const]
    rw [h, show Y t ω = X t ω - X ⊥ ω from rfl, sub_sub_sub_cancel_right]
  have hτ := hY.isLocalizingSequence_leastGE_biSup_enorm hYc P
  refine hτ.hasLocallyIntegrableSup_of_norm_le (fun n ↦ ?_) (fun n ↦ n + C) fun n T ↦
    ⟨0, integrable_zero _ _ _, ?_⟩
  · exact hasStronglyMeasurableSupProcess_iff.2 <| (hY.stopIndicator hrc
      (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  filter_upwards [hjump] with ω hω s _
  rw [Pi.zero_apply, add_zero]
  refine (norm_stopIndicator_le_add_norm_jump (fun r _ ↦ (hYc ω).tendsto_nhdsLT r)
    n.cast_nonneg (fun _ h ↦ (norm_lt_of_lt_leastGE_biSup_enorm h).le) s).trans ?_
  rw [hYjump]
  exact add_le_add_right (hω _) _

end StronglyAdapted

end MeasureTheory
