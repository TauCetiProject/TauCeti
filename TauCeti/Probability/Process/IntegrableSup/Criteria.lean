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
import TauCeti.Topology.Order.Cadlag

/-!
# Criteria for a locally integrable supremum

Let `X` be a strongly adapted process with right-continuous paths and almost surely finite running
suprema, for instance a càdlàg one. The first times `τ n` at which its running supremum
`⨆ s ≤ t, ‖X s ω‖ₑ` reaches the level `n` form a localizing sequence, for every filtration
(`MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_biSup_eNorm`). Before `τ n` the
process is bounded by `n`, so the supremum of the process stopped at `τ n` is controlled by what
happens at the time `τ n` itself. This gives two criteria for a locally integrable supremum
(`TauCeti.HasLocallyIntegrableSup`):

* it is enough that the values of `X` at bounded stopping times are integrable, and in fact that
  this holds locally, for stages of this kind;
* for càdlàg paths, it is enough that, up to each time `T`, the jumps of `X` are almost surely
  bounded by a deterministic constant plus an integrable random variable, both of which may depend
  on `T`. The same then holds for `X - X ⊥`.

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

## Provenance

Both criteria are also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0. The criterion by values at stopping times is
`hasLocallyIntegrableSup_of_integrable_stoppedValue` in
`BrownianMotion/StochasticIntegral/ClassD.lean`, Copyright (c) 2025 Rémy Degenne, by Rémy Degenne,
with code by nick-kuhn, Yongxi Lin, Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying.
The criterion by jumps, for jumps bounded by a constant, is `hasLocallyIntegrableSup_of_jump_le` in
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne.
The argument is the same: stop at a level, and bound the stopped process by the level plus its value
or jump at the stopping time. No code was copied. The proofs there stop at the levels of the norm,
for a finite measure and a filtration satisfying the usual conditions. The proofs here stop at the
levels of the running supremum, which needs no condition on the filtration.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `P` be σ-finite on the initial σ-algebra and let `τ` be a localizing sequence such that the
running supremum of each stopped process is strongly measurable. Suppose that, for each `n` and each
time `T`, the process stopped at `τ n` is almost surely bounded up to `T` by a constant plus an
integrable random variable. Then the process has locally integrable supremum. The constants may
depend on `T` and need not be integrable. -/
theorem ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_norm_le
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι]
    {𝓕 : Filtration ι mΩ} [SigmaFinite (P.trim (𝓕.le ⊥))] [NormedAddCommGroup E]
    {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence 𝓕 τ P) {X : ι → Ω → E}
    (hX : ∀ n, HasStronglyMeasurableSupProcess (stopIndicator (τ n) X))
    (h : ∀ n T, ∃ (c : ℝ) (g : Ω → ℝ), Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ s ≤ T, ‖stopIndicator (τ n) X s ω‖ ≤ c + g ω) :
    HasLocallyIntegrableSup X 𝓕 P := by
  -- Localize also on events of the initial σ-algebra of finite measure.
  set A := spanningSets (P.trim (𝓕.le ⊥))
  have hA (n : ℕ) : MeasurableSet[𝓕 ⊥] (A n) := measurableSet_spanningSets _ n
  refine hasLocallyIntegrableSup_iff.2 (hτ.locally_of_indicator hA (monotone_spanningSets _)
    (ae_of_all _ (eventually_mem_spanningSets _)) fun n ↦ ?_)
  refine .of_lintegral_biSup_lt_top ((hX n).indicator (𝓕.le ⊥ _ (hA n))) fun T ↦ ?_
  obtain ⟨c, g, hg, hle⟩ := h n T
  have hbound : Integrable ((A n).indicator (fun _ ↦ c) + g) P :=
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
right-continuous paths and almost surely finite running suprema, as càdlàg paths do
(`IsCadlag.biSup_eNorm_lt_top`), and have integrable values at bounded stopping times. Then the
process has locally integrable supremum. The paths of `X` itself need not be right-continuous. The
measure is σ-finite on `𝓕 ⊥`, and no condition on the filtration is needed. -/
theorem ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : Locally (fun Y : ι → Ω → E ↦ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖Y s ω‖ₑ < ∞) ∧
      ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
        Integrable (stoppedValue Y τ) P) 𝓕 X P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  obtain ⟨σ, hσ, hY⟩ := locally_iff_stopIndicator.1 hX
  have hρ := hσ.inf_leastGE_biSup_eNorm (fun k ↦ (hY k).1) (fun k ↦ (hY k).2.1)
    fun k ↦ (hY k).2.2.1
  have hτ (k : ℕ) :=
    ((hY k).1.isLocalizingSequence_leastGE_biSup_eNorm (hY k).2.1 (hY k).2.2.1).isStoppingTime k
  refine hρ.hasLocallyIntegrableSup_of_norm_le (fun k ↦ ?_) fun k T ↦ ?_
  all_goals rw [inf_comm, ← stopIndicator_stopIndicator]
  · have hrc := (hY k).2.1
    exact hasStronglyMeasurableSupProcess_iff.2 <| ((hY k).1.stopIndicator hrc
      (hτ k)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  · refine ⟨k, _, ((hY k).2.2.2 _ T ((hτ k).min_const T) fun _ ↦ min_le_right _ _).norm,
      ae_of_all _ fun ω s hs ↦ norm_stopIndicator_le_add_norm_stoppedValue_min (Nat.cast_nonneg k)
        (fun _ h ↦ ?_) hs⟩
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (eNorm_lt_of_lt_leastGE_biSup_eNorm h).le

namespace MeasureTheory.StronglyAdapted

/-- A strongly adapted process with right-continuous paths, almost surely finite running suprema and
integrable values at bounded stopping times has locally integrable supremum. Càdlàg paths have
finite running suprema (`IsCadlag.biSup_eNorm_lt_top`). The measure is σ-finite on `𝓕 ⊥`, and no
condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_of_integrable_stoppedValue (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hfin : ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ∞)
    (hint : ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue (.of_prop ⟨hX, hc, hfin, hint⟩)

/-- Let `X` be a strongly adapted process with càdlàg paths such that, up to each time `T`, its
jumps are almost surely bounded by a constant plus an integrable random variable, both of which may
depend on `T`. Then `X` has locally integrable supremum. Neither the initial value nor the constants
need be integrable. The measure is σ-finite on `𝓕 ⊥`, and no condition on the filtration is
needed. -/
theorem hasLocallyIntegrableSup_of_jump_le_integrable (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω))
    (hjump : ∀ T, ∃ (C : ℝ) (g : Ω → ℝ), Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω - leftLimProcess X t ω‖ ≤ C + g ω) :
    HasLocallyIntegrableSup X 𝓕 P := by
  have hrc (ω : Ω) := (hc ω).isRightContinuous
  have hτ := hX.isLocalizingSequence_leastGE_biSup_eNorm (P := P) hrc
    (ae_of_all _ fun ω ↦ (hc ω).biSup_eNorm_lt_top)
  refine hτ.hasLocallyIntegrableSup_of_norm_le (fun n ↦ ?_) fun n T ↦ ?_
  · exact hasStronglyMeasurableSupProcess_iff.2 <| (hX.stopIndicator hrc
      (hτ.isStoppingTime n)).stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hrc ω).stopIndicator
  obtain ⟨C, g, hg, hle⟩ := hjump T
  refine ⟨n + C, g, hg, ?_⟩
  filter_upwards [hle] with ω hω s hs
  set τ := leastGE (fun t ω ↦ ⨆ r ≤ t, ‖X r ω‖ₑ) n
  have hlt (r : ι) (h : (r : WithTop ι) < τ ω) : ‖X r ω‖ ≤ n := by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (eNorm_lt_of_lt_leastGE_biSup_eNorm h).le
  rw [add_assoc]
  rcases le_or_gt (τ ω) T with hτT | hTτ
  · -- The process is stopped by time `T`, so the jump at the stopping time is bounded.
    refine (norm_stopIndicator_le_add_norm_jump (fun r _ ↦ (hc ω).tendsto_nhdsLT r)
      n.cast_nonneg hlt s).trans (add_le_add_right (hω _ ?_) _)
    exact (WithTop.untopD_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hτT)).2 hτT
  · have hsτ : (s : WithTop ι) < τ ω := (WithTop.coe_le_coe.2 hs).trans_lt hTτ
    rw [stopIndicator_apply_of_lt hsτ]
    exact (hlt s hsτ).trans
      (le_add_of_nonneg_right ((norm_nonneg _).trans (hω ⊥ bot_le)))

/-- A strongly adapted process with càdlàg paths whose jumps are almost surely bounded by a constant
has locally integrable supremum. The initial value need not be integrable. The measure is σ-finite
on `𝓕 ⊥`, and no condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_of_jump_le (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    HasLocallyIntegrableSup X 𝓕 P :=
  hX.hasLocallyIntegrableSup_of_jump_le_integrable hc fun _ ↦ ⟨C, 0, integrable_zero _ _ _,
    hjump.mono fun ω h t _ ↦ by simpa only [Pi.zero_apply, add_zero] using h t⟩

/-- Let `X` be a strongly adapted process with càdlàg paths such that, up to each time `T`, its
jumps are almost surely bounded by a constant plus an integrable random variable, both of which may
depend on `T`. Then `X - X ⊥` has locally integrable supremum. The measure is σ-finite on `𝓕 ⊥`,
and no condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_sub_bot_of_jump_le_integrable (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω))
    (hjump : ∀ T, ∃ (C : ℝ) (g : Ω → ℝ), Integrable g P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω - leftLimProcess X t ω‖ ≤ C + g ω) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  have hY : StronglyAdapted 𝓕 (X - fun _ ↦ X ⊥) :=
    hX.sub fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)
  refine hY.hasLocallyIntegrableSup_of_jump_le_integrable (fun ω ↦ (hc ω).sub .const) fun T ↦ ?_
  obtain ⟨C, g, hg, hle⟩ := hjump T
  refine ⟨C, g, hg, ?_⟩
  filter_upwards [hle] with ω hω t ht
  -- `X` and `X - X ⊥` have the same jumps, as `X ⊥` is constant in time.
  rw [leftLimProcess_sub (Y := fun _ ↦ X ⊥) ((hc ω).tendsto_nhdsLT t) ⟨_, tendsto_const_nhds⟩,
    leftLimProcess_const]
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  exact hω t ht

/-- Let `X` be a strongly adapted process with càdlàg paths whose jumps are almost surely bounded by
a constant. Then `X - X ⊥` has locally integrable supremum. The measure is σ-finite on `𝓕 ⊥`, and no
condition on the filtration is needed. -/
theorem hasLocallyIntegrableSup_sub_bot_of_jump_le (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P :=
  hX.hasLocallyIntegrableSup_sub_bot_of_jump_le_integrable hc fun _ ↦ ⟨C, 0, integrable_zero _ _ _,
    hjump.mono fun ω h t _ ↦ by simpa only [Pi.zero_apply, add_zero] using h t⟩

end MeasureTheory.StronglyAdapted
