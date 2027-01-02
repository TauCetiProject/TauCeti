/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# Localization to an integrable running supremum

Let `X` be a strongly adapted process with right-continuous paths. Its running supremum
`⨆ s ≤ t, ‖X s ω‖ₑ` is adapted, nondecreasing and right-continuous, so the first times at which it
reaches the levels `n` are stopping times for every filtration: neither right continuity nor
completeness of the filtration is needed. Strictly before such a time the norm of `X` is less than
`n`, and only the value at that time is left to be controlled. If the running suprema are finite, as
they are for càdlàg paths, this gives two criteria for `X` to have locally integrable supremum
(`TauCeti.HasLocallyIntegrableSup`):

* the values of `X` at bounded stopping times are integrable;
* the jumps of `X` are bounded.

The first criterion is also stated for processes which have these properties only locally.

## Main statements

* `MeasureTheory.StronglyAdapted.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le`: if the values
  at the stopping times bounded by each time are bounded in `L¹`, then the running suprema of a
  right-continuous process are almost surely finite.
* `MeasureTheory.StronglyAdapted.isStoppingTime_leastGE_biSup_eNorm`: the first times at which the
  running supremum reaches a level are stopping times.
* `IsRightContinuous.lt_leastGE_biSup_eNorm_iff`: a time is before such a time if and only if the
  running supremum at this time is below the level.
* `ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue`: a process which is
  locally strongly adapted, right-continuous, with almost surely finite running suprema and
  integrable values at bounded stopping times, has locally integrable supremum.
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue`: the same
  criterion for a single strongly adapted process. Càdlàg paths have finite running suprema.
* `MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_norm_jump_le`: a strongly adapted
  process with càdlàg paths and bounded jumps has locally integrable supremum.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter VII.

## Provenance

The criterion with integrable values at bounded stopping times follows
`hasLocallyIntegrableSup_of_integrable_stoppedValue` of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn, Yongxi Lin,
Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying. There the measure is finite and the
filtration satisfies the usual conditions. As there, the process is stopped at level times, so that
only its value at the stopping time needs an integrability assumption; the level times here are
those of the running supremum rather than of the norm. No code was copied.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

section LinearOrder

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-! ### Almost sure finiteness of the running supremum -/

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- **A weak maximal inequality on finitely many times.** If the values of a strongly adapted
process at the stopping times bounded by `T` have `L¹` norm at most `C`, then
`l P(∃ s ∈ F, l ≤ ‖X s‖) ≤ C` for every finite set `F` of times before `T`. -/
private lemma MeasureTheory.StronglyAdapted.mul_measure_exists_le_eNorm_le [TopologicalSpace E]
    [ContinuousENorm E] {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X) {F : Finset ι} {T : ι}
    (hF : ∀ s ∈ F, s ≤ T) (l : ℝ≥0) {C : ℝ≥0∞}
    (hC : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P ≤ C) :
    (l : ℝ≥0∞) * P {ω | ∃ s ∈ F, (l : ℝ≥0∞) ≤ ‖X s ω‖ₑ} ≤ C := by
  classical
  set A : ι → Set Ω := fun s ↦ {ω | (l : ℝ≥0∞) ≤ ‖X s ω‖ₑ}
  have hA (s : ι) : MeasurableSet[𝓕 s] (A s) := (hX s).eNorm measurableSet_Ici
  -- Stop at the first time in `F` at which the norm is at least `l`, and at `T` otherwise.
  set τ : Ω → WithTop ι := fun ω ↦ min {s ∈ F | ω ∈ A s}.min (T : WithTop ι)
  have hτ : IsStoppingTime 𝓕 τ := (F.isStoppingTime_min_filter fun s _ ↦ hA s).min_const T
  have hE : MeasurableSet {ω | ∃ s ∈ F, (l : ℝ≥0∞) ≤ ‖X s ω‖ₑ} := by
    simp only [← exists_prop, ofPred_exists]
    exact F.measurableSet_biUnion fun s _ ↦ 𝓕.le s _ (hA s)
  refine le_trans ?_ (hC τ hτ fun _ ↦ min_le_right _ _)
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' hE fun ω ⟨s, hs, hls⟩ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  have hsA : s ∈ {s ∈ F | ω ∈ A s} := Finset.mem_filter.2 ⟨hs, hls⟩
  obtain ⟨m, hm⟩ := Finset.min_of_mem hsA
  have hmT : (m : WithTop ι) ≤ T :=
    hm ▸ (Finset.min_le hsA).trans (WithTop.coe_le_coe.2 (hF s hs))
  have hτm : τ ω = m := by simp only [τ, hm, min_eq_left hmT]
  simp only [stoppedValue, hτm, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact (Finset.mem_filter.1 (Finset.mem_of_min hm)).2

/-- Let `X` be strongly adapted with right-continuous paths and suppose that, for every time `T`,
the values of `X` at the stopping times bounded by `T` are bounded in `L¹`. Then almost every path
of the norm of `X` has a finite running supremum at every time. Neither left limits of the paths nor
any condition on the filtration or the measure is needed. -/
theorem MeasureTheory.StronglyAdapted.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le
    [TopologicalSpace E] [ContinuousENorm E] {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (hbound : ∀ T : ι, ∃ C : ℝ≥0, ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ∞ := by
  -- It is enough to treat a sequence of times which exhausts the time set.
  obtain ⟨u, -, hu⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ι
  suffices h : ∀ T, ∀ᵐ ω ∂P, ⨆ s ≤ T, ‖X s ω‖ₑ < ∞ by
    filter_upwards [ae_all_iff.2 fun n ↦ h (u n)] with ω hω t
    obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
    exact (biSup_mono fun s hs ↦ hs.trans hn).trans_lt (hω n)
  intro T
  obtain ⟨C, hC⟩ := hbound T
  obtain ⟨S, hSc, hST, hS⟩ := TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  have hsup (ω : Ω) : ⨆ s ∈ S, ‖X s ω‖ₑ = ⨆ s ≤ T, ‖X s ω‖ₑ := hS fun s _ ↦
    ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt (hc ω s)
  have hle (l : ℝ≥0) : (l : ℝ≥0∞) * P {ω | ⨆ s ≤ T, ‖X s ω‖ₑ = ∞} ≤ C := by
    refine le_trans ?_ (TauCeti.mul_measure_exists_mem_le_of_forall_finset hSc fun F hF ↦
      hX.mul_measure_exists_le_eNorm_le (fun s hs ↦ hST (hF hs)) (l + 1) hC)
    refine mul_le_mul' (by exact_mod_cast le_self_add) (measure_mono fun ω hω ↦ ?_)
    have h : ((l + 1 : ℝ≥0) : ℝ≥0∞) < ⨆ s ∈ S, ‖X s ω‖ₑ := by
      rw [hsup, show ⨆ s ≤ T, ‖X s ω‖ₑ = ∞ from hω]
      exact ENNReal.coe_lt_top
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 h
    obtain ⟨hsS, hs⟩ := lt_iSup_iff.1 hs
    exact ⟨s, hsS, hs.le⟩
  have hzero : P {ω | ⨆ s ≤ T, ‖X s ω‖ₑ = ∞} = 0 := by
    by_contra h0
    obtain ⟨l, hl⟩ := ENNReal.exists_nat_mul_gt h0 (ENNReal.coe_ne_top (r := C))
    exact hl.not_ge (by simpa using hle l)
  exact (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun ω hω ↦ lt_top_iff_ne_top.2 hω

end LinearOrder

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ}

/-! ### Level times of the running supremum -/

omit [SecondCountableTopology ι] in
/-- The running supremum of the extended norm of a right-continuous path is right-continuous. -/
private lemma isRightContinuous_biSup_eNorm [TopologicalSpace E] [ContinuousENorm E] {f : ι → E}
    (hf : IsRightContinuous f) : IsRightContinuous fun t ↦ ⨆ s ≤ t, ‖f s‖ₑ := by
  have hnorm : IsRightContinuous fun t ↦ ‖f t‖ₑ := fun t ↦
    ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt (hf t)
  simpa only [sSup_image, mem_Iic] using hnorm.sSup_image_Iic

/-- For a strongly adapted process with right-continuous paths, the first time at which the running
supremum of its norm reaches a level `c` is a stopping time. The filtration is arbitrary. -/
theorem MeasureTheory.StronglyAdapted.isStoppingTime_leastGE_biSup_eNorm [TopologicalSpace E]
    [ContinuousENorm E] {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (c : ℝ≥0∞) :
    IsStoppingTime 𝓕 (leastGE (fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) c) := by
  borelize ι
  have hnorm (ω : Ω) : IsRightContinuous fun t ↦ ‖X t ω‖ₑ := fun t ↦
    ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt (hc ω t)
  exact (Adapted.isProgressive_biSup_le_of_isRightContinuous (fun t ↦ (hX t).eNorm)
    hnorm).adapted.isStoppingTime_hittingAfter_of_monotone
    (fun ω _ _ hst ↦ biSup_mono fun _ h ↦ h.trans hst)
    (fun ω ↦ isRightContinuous_biSup_eNorm (hc ω)) isClosed_Ici (IsUpperSet.Ici c) ⊥

omit [SecondCountableTopology ι] in
/-- A time `t` is before the first time at which the running supremum of the norm of a
right-continuous path reaches the level `c` if and only if this supremum is less than `c` at `t`. -/
theorem IsRightContinuous.lt_leastGE_biSup_eNorm_iff [TopologicalSpace E] [ContinuousENorm E]
    {X : ι → Ω → E} {ω : Ω} (hc : IsRightContinuous (X · ω)) {c : ℝ≥0∞} {t : ι} :
    (t : WithTop ι) < leastGE (fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) c ω ↔ ⨆ s ≤ t, ‖X s ω‖ₑ < c := by
  have hmono : Monotone fun t ↦ ⨆ s ≤ t, ‖X s ω‖ₑ :=
    fun _ _ hst ↦ biSup_mono fun _ h ↦ h.trans hst
  exact (Monotone.lt_hittingAfter_Ici_iff (A := fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) (n := ⊥) hmono
    (isRightContinuous_iff_continuousWithinAt_Ici.1 (isRightContinuous_biSup_eNorm hc))).trans
    (by simp)

variable [NormedAddCommGroup E] {X : ι → Ω → E}

/-- A process which locally has a property `p` of strongly adapted right-continuous processes with
almost surely finite running suprema has a localizing sequence `σ` along which the stopped process
is a process with the property `p`, stopped at a stopping time `ρ` before which its norm is at most
`n`. -/
private lemma exists_isLocalizingSequence_stopIndicator_norm_le {p : (ι → Ω → E) → Prop}
    (hX : Locally p 𝓕 X P)
    (hp : ∀ Y, p Y → StronglyAdapted 𝓕 Y ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖Y s ω‖ₑ < ∞) :
    ∃ σ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 σ P ∧ ∀ n : ℕ, ∃ Y, p Y ∧
      ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ stopIndicator (σ n) X = stopIndicator ρ Y ∧
        ∀ ω (t : ι), (t : WithTop ι) < ρ ω → ‖Y t ω‖ ≤ n := by
  obtain ⟨τ, hτ, hY⟩ := locally_iff_stopIndicator.1 hX
  set Y : ℕ → ι → Ω → E := fun n ↦ stopIndicator (τ n) X
  set S : ℕ → ι → Ω → ℝ≥0∞ := fun n t ω ↦ ⨆ s ≤ t, ‖Y n s ω‖ₑ
  set ρ : ℕ → Ω → WithTop ι := fun n ↦ leastGE (S n) n
  have hρ (n : ℕ) : IsStoppingTime 𝓕 (ρ n) :=
    (hp _ (hY n)).1.isStoppingTime_leastGE_biSup_eNorm (hp _ (hY n)).2.1 n
  have hρ_lt (n : ℕ) (ω : Ω) (t : ι) : (t : WithTop ι) < ρ n ω ↔ S n t ω < n :=
    ((hp _ (hY n)).2.1 ω).lt_leastGE_biSup_eNorm_iff
  -- Up to the time `τ n`, the stopped process `Y n` and its running supremum do not depend on `n`.
  have hS_eq (n : ℕ) (ω : Ω) (t : ι) (ht : (t : WithTop ι) < τ n ω) :
      S n t ω = ⨆ s ≤ t, ‖X s ω‖ₑ :=
    iSup_congr fun s ↦ iSup_congr fun hs ↦ congrArg (‖·‖ₑ)
      (stopIndicator_apply_of_lt ((WithTop.coe_le_coe.2 hs).trans_lt ht))
  refine ⟨fun n ω ↦ min (τ n ω) (ρ n ω),
    { isStoppingTime := fun n ↦ (hτ.isStoppingTime n).min (hρ n), tendsto_top := ?_, mono := ?_ },
    fun n ↦ ⟨Y n, hY n, ρ n, hρ n, ?_, fun ω t ht ↦ ?_⟩⟩
  · filter_upwards [hτ.tendsto_top, hτ.mono, ae_all_iff.2 fun n ↦ (hp _ (hY n)).2.2]
      with ω htop hmono hfin
    refine (WithTop.tendsto_nhds_top_iff _).2 fun t ↦ ?_
    obtain ⟨k, hk⟩ := ((WithTop.tendsto_nhds_top_iff _).1 htop t).exists
    filter_upwards [eventually_ge_atTop k, ENNReal.tendsto_nat_nhds_top.eventually
      (eventually_gt_nhds (hfin k t))] with n hkn hn
    have htn : (t : WithTop ι) < τ n ω := hk.trans_le (hmono hkn)
    refine lt_min htn ((hρ_lt n ω t).2 ?_)
    rwa [hS_eq n ω t htn, ← hS_eq k ω t hk]
  · filter_upwards [hτ.mono] with ω hmono n m hnm
    refine le_min ((min_le_left _ _).trans (hmono hnm)) (le_of_not_gt fun h ↦ ?_)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    rw [← hr, lt_min_iff] at h
    refine lt_irrefl (r : WithTop ι) ((((hρ_lt m ω r).2 ?_).trans_le hr.symm.le))
    rw [hS_eq m ω r (h.1.trans_le (hmono hnm)), ← hS_eq n ω r h.1]
    exact ((hρ_lt n ω r).1 h.2).trans_le (Nat.cast_le.2 hnm)
  · change stopIndicator (τ n ⊓ ρ n) X = stopIndicator (ρ n) (stopIndicator (τ n) X)
    rw [stopIndicator_stopIndicator, inf_comm]
  · have h : ‖Y n t ω‖ₑ < n :=
      (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Y n s ω‖ₑ) t le_rfl).trans_lt ((hρ_lt n ω t).1 ht)
    rw [← ofReal_norm, ← ENNReal.ofReal_natCast] at h
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h).le

/-! ### Criteria for a locally integrable supremum -/

variable [MeasurableSpace ι] [OpensMeasurableSpace ι] [SigmaFinite (P.trim (𝓕.le ⊥))]

/-- Suppose that `X` locally has a property `p` of strongly adapted right-continuous processes with
almost surely finite running suprema, and that the norm of a process with the property `p`, stopped
at a stopping time `ρ` before which its norm is at most `n`, is bounded on events of the initial
σ-algebra by an integrable function `g`. Then `X` has locally integrable supremum. -/
private lemma hasLocallyIntegrableSup_of_locally_of_bound {p : (ι → Ω → E) → Prop}
    (hX : Locally p 𝓕 X P)
    (hp : ∀ Y, p Y → StronglyAdapted 𝓕 Y ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖Y s ω‖ₑ < ∞)
    (hbound : ∀ Y, p Y → ∀ (ρ : Ω → WithTop ι) (n : ℕ), IsStoppingTime 𝓕 ρ →
      (∀ ω (t : ι), (t : WithTop ι) < ρ ω → ‖Y t ω‖ ≤ n) → ∀ A, MeasurableSet[𝓕 ⊥] A → P A < ∞ →
        ∀ T : ι, ∃ g : Ω → ℝ, Integrable g P ∧
          ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ T, ‖stopIndicator ρ Y t ω‖ ≤ g ω) :
    HasLocallyIntegrableSup X 𝓕 P := by
  obtain ⟨σ, hσ, h⟩ := exists_isLocalizingSequence_stopIndicator_norm_le hX hp
  -- Localize also on events `A n` of the initial σ-algebra of finite measure.
  set A := spanningSets (P.trim (𝓕.le ⊥))
  have hA (n : ℕ) : MeasurableSet[𝓕 ⊥] (A n) := measurableSet_spanningSets _ n
  refine hasLocallyIntegrableSup_iff.2 (hσ.locally_of_indicator hA (monotone_spanningSets _)
    (ae_of_all _ (eventually_mem_spanningSets _)) fun n ↦ ?_)
  obtain ⟨Y, hY, ρ, hρ, heq, hle⟩ := h n
  have hrc : ∀ ω, IsRightContinuous (Y · ω) := (hp Y hY).2.1
  have hsup : HasStronglyMeasurableSupProcess (stopIndicator (σ n) X) := by
    rw [heq, hasStronglyMeasurableSupProcess_iff]
    have hadapted := (hp Y hY).1.stopIndicator hrc hρ
    exact hadapted.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
      fun ω ↦ (hrc ω).stopIndicator
  refine .of_lintegral_biSup_lt_top (hsup.indicator (𝓕.le ⊥ _ (hA n))) fun T ↦ ?_
  obtain ⟨g, hg, hgY⟩ := hbound Y hY ρ n hρ hle (A n) (hA n)
    (measure_spanningSets_trim_lt_top (𝓕.le ⊥) P n) T
  refine (lintegral_mono_ae ?_).trans_lt (hg.indicator (𝓕.le ⊥ _ (hA n))).2
  filter_upwards [hgY] with ω hω
  refine iSup₂_le fun t ht ↦ ?_
  by_cases hωA : ω ∈ A n
  · rw [indicator_of_mem hωA, indicator_of_mem hωA, heq, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hω hωA t ht)).trans (Real.ofReal_le_eNorm _)
  · simp [indicator_of_notMem hωA]

/-- A process which is locally strongly adapted, with right-continuous paths whose running suprema
are almost surely finite, and with integrable values at bounded stopping times, has locally
integrable supremum. Càdlàg paths have finite running suprema (`IsCadlag.biSup_eNorm_lt_top`). The
measure is σ-finite on the initial σ-algebra, and the filtration is arbitrary. -/
theorem ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : Locally (fun Y ↦ StronglyAdapted 𝓕 Y ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖Y s ω‖ₑ < ∞) ∧
      ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
        Integrable (stoppedValue Y τ) P) 𝓕 X P) :
    HasLocallyIntegrableSup X 𝓕 P := by
  refine hasLocallyIntegrableSup_of_locally_of_bound hX (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    fun Y hY ρ n hρ hle A _ hPA T ↦ ?_
  refine ⟨A.indicator (fun _ ↦ (n : ℝ)) + fun ω ↦ ‖stoppedValue Y (fun ω ↦ min (ρ ω) T) ω‖,
    ?_, ae_of_all _ fun ω hω t ht ↦ ?_⟩
  · exact ((integrableOn_const hPA.ne).integrable_indicator (𝓕.le ⊥ _ ‹_›)).add
      (hY.2.2.2 _ T (hρ.min_const T) fun _ ↦ min_le_right _ _).norm
  · simpa only [Pi.add_apply, indicator_of_mem hω] using
      norm_stopIndicator_le_add_norm_stoppedValue_min n.cast_nonneg (hle ω) ht

/-- A strongly adapted process with right-continuous paths whose running suprema are almost surely
finite, and whose values at bounded stopping times are integrable, has locally integrable supremum.
The measure is σ-finite on the initial σ-algebra, and the filtration is arbitrary. -/
theorem MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsRightContinuous (X · ω))
    (hfin : ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ∞)
    (hint : ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      Integrable (stoppedValue X τ) P) :
    HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue (.of_prop ⟨hX, hc, hfin, hint⟩)

/-- A strongly adapted process with càdlàg paths whose jumps `X t - X₋ t` are almost surely bounded
in norm by a constant has locally integrable supremum. The measure is σ-finite on the initial
σ-algebra, and the filtration is arbitrary. The initial value `X ⊥` need not be integrable. -/
theorem MeasureTheory.StronglyAdapted.hasLocallyIntegrableSup_of_norm_jump_le
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hjump : ∀ᵐ ω ∂P, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    HasLocallyIntegrableSup X 𝓕 P := by
  refine hasLocallyIntegrableSup_of_locally_of_bound (p := (· = X)) (.of_prop rfl)
    (fun Y hY ↦ hY ▸ ⟨hX, fun ω ↦ (hc ω).isRightContinuous,
      ae_of_all _ fun ω ↦ (hc ω).biSup_eNorm_lt_top⟩) fun Y hY ρ n _ hle A hA hPA T ↦ ?_
  subst Y
  refine ⟨A.indicator fun _ ↦ n + C, (integrableOn_const hPA.ne).integrable_indicator
    (𝓕.le ⊥ _ hA), hjump.mono fun ω hω hωA t _ ↦ ?_⟩
  have hC : 0 ≤ C := by simpa using hω ⊥
  rw [indicator_of_mem hωA]
  rcases eq_bot_or_bot_lt (ρ ω) with hρ | hρ
  · rw [stopIndicator_apply_of_eq_bot hρ, norm_zero]
    positivity
  rw [stopIndicator_apply, ite_eq_left hρ]
  -- The time `u = min t (ρ ω)` is either strictly before `ρ ω` or equal to it.
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (t : WithTop ι) (ρ ω)))
  rw [← hu, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rcases (hu.le.trans (min_le_right _ _)).lt_or_eq with huρ | huρ
  · exact (hle ω u huρ).trans (le_add_of_nonneg_right hC)
  -- At the time `ρ ω`, the value is the left limit, of norm at most `n`, plus the jump.
  have hu_min : ¬ IsMin u := fun h ↦ by
    rw [← huρ, h.eq_bot] at hρ
    exact lt_irrefl _ hρ
  have hleft : leftLimProcess X u ω ∈ Metric.closedBall (0 : E) n :=
    leftLimProcess_mem_of_isClosed Metric.isClosed_closedBall hu_min
      ((hc ω).tendsto_nhdsLT u) fun s hs ↦
        mem_closedBall_zero_iff.2 (hle ω s (huρ ▸ WithTop.coe_lt_coe.2 hs))
  exact (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add (mem_closedBall_zero_iff.1 hleft) (hω u))
