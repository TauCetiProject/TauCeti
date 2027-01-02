/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StoppedProcessBefore
import TauCeti.Probability.Process.SupremumProcess

/-!
# Criteria for a locally integrable supremum

Let `X` be a strongly adapted process with càdlàg paths. The first times `τ n` at which its running
supremum `⨆ s ≤ t, ‖X s ω‖ₑ` reaches the level `n` form a localizing sequence, for every filtration
(`MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_biSup_eNorm`). Before `τ n` the
process is bounded by `n`, so the supremum of the process stopped at `τ n` is controlled by what
happens at the time `τ n` itself. This gives two criteria for a locally integrable supremum
(`TauCeti.HasLocallyIntegrableSup`):

* it is enough that the values of `X` at bounded stopping times are integrable, and in fact that
  this holds locally, for adapted càdlàg stages;
* it is enough that all the jumps of `X` are almost surely bounded by a single deterministic
  constant plus a single integrable random variable. The same then holds for `X - X ⊥`.

Both criteria assume σ-finiteness on the initial σ-algebra `𝓕 ⊥`, which holds in particular for
every finite measure. No other condition is put on the filtration.

## Main statements

* `ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue`
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue`
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_jump_le_integrable` and
  `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_jump_le`
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_sub_bot_of_jump_le_integrable` and
  `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_sub_bot_of_jump_le`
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

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {𝓕 : Filtration ι mΩ}
  [SigmaFinite (P.trim (𝓕.le ⊥))] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- Suppose that, along a localizing sequence, the stopped processes are strongly adapted, have
càdlàg paths, and have integrable values at bounded stopping times. Then the process has locally
integrable supremum. The paths of `X` itself need not be càdlàg. The measure is σ-finite on `𝓕 ⊥`,
and no condition on the filtration is needed. -/
theorem ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : Locally (fun Y : ι → Ω → E ↦ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
        Integrable (stoppedValue Y τ) P) 𝓕 X P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  obtain ⟨σ, hσ, hY⟩ := locally_iff_stopIndicator.1 hX
  have hρ := hσ.inf_leastGE_biSup_eNorm (fun k ↦ (hY k).1) fun k ↦ (hY k).2.1
  have hτ (k : ℕ) :=
    ((hY k).1.isLocalizingSequence_leastGE_biSup_eNorm (hY k).2.1 P).isStoppingTime k
  refine hρ.hasLocallyIntegrableSup_of_norm_le (fun k ↦ ?_) (fun k ↦ k) fun k T ↦ ?_
  all_goals rw [inf_comm, ← stopIndicator_stopIndicator]
  · have hrc (ω : Ω) := ((hY k).2.1 ω).isRightContinuous
    exact hasStronglyMeasurableSupProcess_iff.2 <| ((hY k).1.stopIndicator hrc
      (hτ k)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  · exact ⟨_, ((hY k).2.2 _ T ((hτ k).min_const T) fun _ ↦ min_le_right _ _).norm,
      ae_of_all _ fun ω s hs ↦ norm_stopIndicator_le_add_norm_stoppedValue_min (Nat.cast_nonneg k)
        (fun _ h ↦ (norm_lt_of_lt_leastGE_biSup_eNorm h).le) hs⟩

namespace MeasureTheory.StronglyAdapted

/-- A strongly adapted process with càdlàg paths whose values at bounded stopping times are
integrable has locally integrable supremum. The measure is σ-finite on `𝓕 ⊥`, and no condition on
the filtration is needed. -/
theorem hasLocallyIntegrableSup_of_integrable_stoppedValue (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω))
    (hint : ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue (.of_prop ⟨hX, hc, hint⟩)

/-- A strongly adapted process with càdlàg paths whose jumps are almost surely bounded by a constant
plus an integrable random variable has locally integrable supremum. Neither the initial value nor
the constant need be integrable. The measure is σ-finite on `𝓕 ⊥`, and no condition on the
filtration is needed. -/
theorem hasLocallyIntegrableSup_of_jump_le_integrable (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ} {g : Ω → ℝ} (hg : Integrable g P)
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C + g ω) :
    HasLocallyIntegrableSup X 𝓕 P := by
  have hrc (ω : Ω) := (hc ω).isRightContinuous
  have hτ := hX.isLocalizingSequence_leastGE_biSup_eNorm hc P
  refine hτ.hasLocallyIntegrableSup_of_norm_le (fun n ↦ ?_) (fun n ↦ n + C) fun n T ↦
    ⟨g, hg, ?_⟩
  · exact hasStronglyMeasurableSupProcess_iff.2 <| (hX.stopIndicator hrc
      (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  filter_upwards [hjump] with ω hω s _
  rw [add_assoc]
  exact (norm_stopIndicator_le_add_norm_jump (fun r _ ↦ (hc ω).tendsto_nhdsLT r)
    n.cast_nonneg (fun _ h ↦ (norm_lt_of_lt_leastGE_biSup_eNorm h).le) s).trans
      (add_le_add_right (hω _) _)

/-- A strongly adapted process with càdlàg paths whose jumps are almost surely bounded by a constant
has locally integrable supremum. The initial value need not be integrable. The measure is σ-finite
on `𝓕 ⊥`, and no condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_of_jump_le (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    HasLocallyIntegrableSup X 𝓕 P :=
  hX.hasLocallyIntegrableSup_of_jump_le_integrable hc (C := C) (integrable_zero _ _ _)
    (by simpa only [Pi.zero_apply, add_zero] using hjump)

/-- Let `X` be a strongly adapted process with càdlàg paths whose jumps are almost surely bounded by
a constant plus an integrable random variable. Then `X - X ⊥` has locally integrable supremum. The
measure is σ-finite on `𝓕 ⊥`, and no condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_sub_bot_of_jump_le_integrable (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ} {g : Ω → ℝ} (hg : Integrable g P)
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C + g ω) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  have hY : StronglyAdapted 𝓕 (X - fun _ ↦ X ⊥) :=
    hX.sub fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)
  refine hY.hasLocallyIntegrableSup_of_jump_le_integrable (C := C)
    (fun ω ↦ (hc ω).sub .const) hg ?_
  filter_upwards [hjump] with ω hω t
  -- `X` and `X - X ⊥` have the same jumps.
  have hbot : ∃ l, Tendsto (fun _ : ι ↦ X ⊥ ω) (𝓝[<] t) (𝓝 l) := ⟨_, tendsto_const_nhds⟩
  rw [leftLimProcess_sub (Y := fun _ ↦ X ⊥) ((hc ω).tendsto_nhdsLT t) hbot, leftLimProcess_const,
    Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
  exact hω t

/-- Let `X` be a strongly adapted process with càdlàg paths whose jumps are almost surely bounded by
a constant. Then `X - X ⊥` has locally integrable supremum. The measure is σ-finite on `𝓕 ⊥`, and no
condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_sub_bot_of_jump_le (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P :=
  hX.hasLocallyIntegrableSup_sub_bot_of_jump_le_integrable hc (C := C) (integrable_zero _ _ _)
    (by simpa only [Pi.zero_apply, add_zero] using hjump)

end MeasureTheory.StronglyAdapted
