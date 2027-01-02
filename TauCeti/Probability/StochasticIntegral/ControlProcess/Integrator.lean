/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.SimpleProcess.Integral.Tail
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.StochasticIntegral.ControlProcess.FiniteVariation

/-!
# Integrators with a control process

The stochastic integral `∫ B(V, dX)` against a process `X` with a control process has good
properties when `X` has almost everywhere strongly measurable values and almost surely
right-continuous paths. This file bundles these three hypotheses in the predicate
`ContinuousLinearMap.IsControlledIntegrator B X 𝓕 P`, and proves that the integrators satisfying
them are stable under linear combinations, continuous linear maps and stopping. Strongly adapted
processes of finite variation are examples.

For such an integrator, the integrals of the predictable processes bounded by `c` have the same
uniform tails as the elementary integrals of the simple processes bounded by `c`. Hence uniform
estimates over all bounded predictable integrands can be checked on simple processes, for which the
integral is a finite sum. This is used to study the Émery topology.

## Main definitions

* `ContinuousLinearMap.IsControlledIntegrator B X 𝓕 P`: `X` has almost everywhere strongly
  measurable values, almost surely right-continuous paths, and a control process for `B`.

## Main statements

* `ContinuousLinearMap.IsControlledIntegrator.add`, `sub`, `neg`, `const_smul`,
  `comp_of_intertwining`, `stoppedProcess`: stability properties.
* `TauCeti.HasFiniteVariation.isControlledIntegrator`: strongly adapted processes of finite
  variation are controlled integrators.
* `ContinuousLinearMap.measure_lt_iSup_eNorm_stochIntegral_le`: the tails of the integral of a
  process bounded by `c` are at most the uniform tails of the elementary integrals of the simple
  processes bounded by `c`. This does not need a control process.
* `ContinuousLinearMap.IsControlledIntegrator.iSup_measure_lt_iSup_eNorm_stochIntegral`: the
  supremum of `P (ε < sup_{t ≤ T} ‖∫_{(⊥, t]} B(V, dX)‖)` over the predictable processes `V` bounded
  by `c` is the supremum over the simple processes bounded by `c`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23 and §24.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap

variable {ι Ω E F F' G G' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ Y : ι → Ω → F}

section Stability

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- `X` is a **controlled integrator** for the continuous bilinear map `B` if it has almost
everywhere strongly measurable values, almost surely right-continuous paths, and a control process
for `B`. These are the hypotheses under which the stochastic integral `∫ B(V, dX)` is characterized
by the elementary integrals of simple processes. -/
structure IsControlledIntegrator (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : Prop where
  /-- The values are almost everywhere strongly measurable. -/
  aestronglyMeasurable (t : ι) : AEStronglyMeasurable (X t) P
  /-- The paths are almost surely right-continuous. -/
  ae_isRightContinuous : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)
  /-- There is a control process. -/
  exists_isControlProcess : ∃ A : ι → Ω → ℝ, B.IsControlProcess X A 𝓕 P

/-- A process constant in time, with an almost everywhere strongly measurable value, is a controlled
integrator. -/
theorem isControlledIntegrator_const (B : E →L[ℝ] F →L[ℝ] G) {c : Ω → F}
    (hc : AEStronglyMeasurable c P) :
    B.IsControlledIntegrator (fun _ ↦ c) 𝓕 P where
  aestronglyMeasurable _ := hc
  ae_isRightContinuous := ae_of_all _ fun _ ↦ IsRightContinuous.const
  exists_isControlProcess := ⟨0, B.isControlProcess_const_zero c 𝓕 P⟩

namespace IsControlledIntegrator

/-- A process indistinguishable from a controlled integrator is a controlled integrator. -/
theorem congr (hX : B.IsControlledIntegrator X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    B.IsControlledIntegrator Y 𝓕 P where
  aestronglyMeasurable t := (hX.aestronglyMeasurable t).congr (h.mono fun _ hω ↦ hω t)
  ae_isRightContinuous := by
    filter_upwards [hX.ae_isRightContinuous, h] with ω hω h_eq
    rwa [← funext h_eq]
  exists_isControlProcess :=
    let ⟨A, hA⟩ := hX.exists_isControlProcess
    ⟨A, hA.congr (h.mono fun _ hω t ↦ by simp only [hω])⟩

/-- A scalar multiple of a controlled integrator is a controlled integrator. -/
theorem const_smul (hX : B.IsControlledIntegrator X 𝓕 P) (c : ℝ) :
    B.IsControlledIntegrator (c • X) 𝓕 P where
  aestronglyMeasurable t := (hX.aestronglyMeasurable t).const_smul c
  ae_isRightContinuous := hX.ae_isRightContinuous.mono fun _ hω ↦ hω.const_smul c
  exists_isControlProcess :=
    let ⟨_, hA⟩ := hX.exists_isControlProcess
    ⟨_, hA.smul c⟩

/-- The opposite of a controlled integrator is a controlled integrator. -/
theorem neg (hX : B.IsControlledIntegrator X 𝓕 P) : B.IsControlledIntegrator (-X) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hX.const_smul (-1)

/-- The sum of two controlled integrators is a controlled integrator. -/
theorem add [CompactIccSpace ι] (hX₁ : B.IsControlledIntegrator X₁ 𝓕 P)
    (hX₂ : B.IsControlledIntegrator X₂ 𝓕 P) : B.IsControlledIntegrator (X₁ + X₂) 𝓕 P where
  aestronglyMeasurable t := (hX₁.aestronglyMeasurable t).add (hX₂.aestronglyMeasurable t)
  ae_isRightContinuous := by
    filter_upwards [hX₁.ae_isRightContinuous, hX₂.ae_isRightContinuous] with ω h₁ h₂
    exact h₁.add h₂
  exists_isControlProcess :=
    let ⟨_, hA₁⟩ := hX₁.exists_isControlProcess
    let ⟨_, hA₂⟩ := hX₂.exists_isControlProcess
    ⟨_, hA₁.add hX₁.ae_isRightContinuous hX₁.aestronglyMeasurable hA₂⟩

/-- The difference of two controlled integrators is a controlled integrator. -/
theorem sub [CompactIccSpace ι] (hX₁ : B.IsControlledIntegrator X₁ 𝓕 P)
    (hX₂ : B.IsControlledIntegrator X₂ 𝓕 P) : B.IsControlledIntegrator (X₁ - X₂) 𝓕 P := by
  simpa only [sub_eq_add_neg] using hX₁.add hX₂.neg

/-- **Images by linear maps.** If `L : F →L[ℝ] F'` and `M : G →L[ℝ] G'` intertwine `B` and `B'`,
that is `B' e (L x) = M (B e x)`, then `L ∘ X` is a controlled integrator for `B'` if `X` is one for
`B`. For the scalar multiplications of `F` and `F'`, take `M = L`. -/
theorem comp_of_intertwining {B' : E →L[ℝ] F' →L[ℝ] G'} (hX : B.IsControlledIntegrator X 𝓕 P)
    (L : F →L[ℝ] F') (M : G →L[ℝ] G') (h : ∀ e x, B' e (L x) = M (B e x)) :
    B'.IsControlledIntegrator (fun t ω ↦ L (X t ω)) 𝓕 P where
  aestronglyMeasurable t := L.continuous.comp_aestronglyMeasurable (hX.aestronglyMeasurable t)
  ae_isRightContinuous := hX.ae_isRightContinuous.mono fun _ hω ↦ hω.continuous_comp L.continuous
  exists_isControlProcess :=
    let ⟨_, hA⟩ := hX.exists_isControlProcess
    ⟨_, hA.comp_of_intertwining L M le_rfl h⟩

/-- A controlled integrator remains a controlled integrator when it is stopped at an almost
everywhere measurable random time. This time need not be a stopping time. -/
theorem stoppedProcess (hX : B.IsControlledIntegrator X 𝓕 P) {τ : Ω → WithTop ι}
    (hτ : AEMeasurable τ P) :
    B.IsControlledIntegrator (MeasureTheory.stoppedProcess X τ) 𝓕 P where
  aestronglyMeasurable :=
    hτ.aestronglyMeasurable_stoppedProcess hX.aestronglyMeasurable hX.ae_isRightContinuous
  ae_isRightContinuous := hX.ae_isRightContinuous.mono fun _ hω ↦ hω.stoppedProcess
  exists_isControlProcess :=
    let ⟨A, hA⟩ := hX.exists_isControlProcess
    ⟨A, hA.stoppedProcess τ⟩

/-- A bounded predictable process is integrable with respect to every controlled integrator. -/
theorem isStochIntegrable_of_norm_le (hX : B.IsControlledIntegrator X 𝓕 P) {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) {c : ℝ} (hVc : ∀ t ω, ‖V t ω‖ ≤ c) :
    B.IsStochIntegrable V X 𝓕 P :=
  let ⟨_, hA⟩ := hX.exists_isControlProcess
  hA.isStochIntegrable_of_bddAbove hV fun ω _ ↦ ⟨c, by rintro _ ⟨s, -, rfl⟩; exact hVc s ω⟩

end IsControlledIntegrator

/-- A strongly adapted process of finite variation is a controlled integrator, for every continuous
bilinear map. -/
theorem _root_.TauCeti.HasFiniteVariation.isControlledIntegrator [CompactIccSpace ι]
    (hX : HasFiniteVariation X) (hX_adapted : StronglyAdapted 𝓕 X) (B : E →L[ℝ] F →L[ℝ] G)
    (P : Measure Ω) : B.IsControlledIntegrator X 𝓕 P where
  aestronglyMeasurable t := ((hX_adapted t).mono (𝓕.le t)).aestronglyMeasurable
  ae_isRightContinuous := ae_of_all _ hX.isRightContinuous
  exists_isControlProcess := ⟨_, hX.isControlProcess hX_adapted B P⟩

end Stability

/-! ### Bounded integrands -/

section BoundedIntegrands

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}
  {V : ι → Ω → E} {c : ℝ}

/-- **From simple to general integrands.** Let `X` have almost everywhere strongly measurable values
and almost surely right-continuous paths, and let the paths of `V` be almost surely bounded by `c`
at the times `t > ⊥`. Then `P (ε < sup_{t ≤ T} ‖∫_{(⊥, t]} B(V, dX)‖)` is at most the uniform tail
of the elementary integrals of the simple processes bounded by `c`. The measure need not be finite.
If `V` is not integrable, for instance because it is not predictable or because `X` has no control
process, then the integral is `0`. -/
theorem measure_lt_iSup_eNorm_stochIntegral_le [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hVc : ∀ᵐ ω ∂P, ∀ t, ⊥ < t → ‖V t ω‖ ≤ c) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε < ⨆ t ≤ T, ‖B.stochIntegral V X 𝓕 P t ω‖ₑ} ≤ integralTail B X 𝓕 P c T ε := by
  rcases lt_or_ge c 0 with hc | hc
  · -- almost surely there is no time after `⊥`, and the integral vanishes at `⊥`
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [hVc] with ω hω
    have h_bot (t : ι) : t = ⊥ :=
      not_bot_lt_iff.1 fun ht ↦ ((norm_nonneg _).trans (hω t ht)).not_gt hc
    simp [h_bot, stochIntegral_bot]
  rcases stochIntegral_eq_zero_or B V X 𝓕 P with ⟨-, h_eq⟩ | ⟨A, W₀, hW₀, h_eq⟩
  · simp [h_eq]
  -- the sequence which defines the integral is compared with a bounded one for the same control
  -- process, so no finiteness of the measure is needed
  obtain ⟨W, hW, hWc⟩ := hW₀.exists_norm_le hc hVc
  have h_lim := hW.ae_tendsto hX hX_rc
  have h_indist := hW₀.indist_of_le hX hX_rc hW (ae_of_all _ fun _ _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ le_rfl) (hW₀.ae_tendsto hX hX_rc) h_lim
  refine measure_le_of_eventually_mem_of_frequently_measure_le (l := atTop)
    (G := fun n ↦ {ω | ε < ⨆ t ≤ T, ‖(W n ●[B] X) t ω‖ₑ}) ?_
    (Frequently.of_forall fun n ↦
      (W n).measure_lt_iSup_eNorm_integral_le_integralTail (hWc n))
  filter_upwards [h_lim, h_indist] with ω hω h_eq' hε
  simp only [h_eq, h_eq', lt_iSup_iff] at hε ⊢
  obtain ⟨t, ht, hε⟩ := hε
  exact ((hω t).eNorm.eventually_const_lt hε).mono fun n hn ↦ ⟨t, ht, hn⟩

/-- Let `X` have almost everywhere strongly measurable values and almost surely right-continuous
paths, and let `δ < ε`. The supremum of `P (ε ≤ sup_{t ≤ T} ‖∫_{(⊥, t]} B(V, dX)‖)` over the
predictable processes `V` bounded by `c` is at most the uniform tail at the level `δ` of the
elementary integrals of the simple processes bounded by `c`. No control process is needed. -/
theorem iSup_measure_le_iSup_eNorm_stochIntegral_le [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (c : ℝ)
    (T : ι) {δ ε : ℝ≥0∞} (hδε : δ < ε) :
    ⨆ (V : ι → Ω → E) (_ : IsStronglyPredictable 𝓕 V) (_ : ∀ t ω, ‖V t ω‖ ≤ c),
        P {ω | ε ≤ ⨆ t ≤ T, ‖B.stochIntegral V X 𝓕 P t ω‖ₑ} ≤ integralTail B X 𝓕 P c T δ := by
  refine iSup₂_le fun V _ ↦ iSup_le fun hVc ↦ le_trans (measure_mono fun ω (hω : ε ≤ _) ↦ ?_)
    (measure_lt_iSup_eNorm_stochIntegral_le B hX hX_rc (ae_of_all _ fun ω t _ ↦ hVc t ω) T δ)
  exact hδε.trans_le hω

namespace IsControlledIntegrator

/-- The stochastic integral of a simple process against a controlled integrator is its elementary
integral. -/
theorem stochIntegral_simpleProcess [CompleteSpace G] (hX : B.IsControlledIntegrator X 𝓕 P)
    (W : SimpleProcess E 𝓕) : B.stochIntegral W X 𝓕 P ≡ᵐ[P] (W ●[B] X) :=
  let ⟨_, hA⟩ := hX.exists_isControlProcess
  hA.stochIntegral_simpleProcess hX.aestronglyMeasurable hX.ae_isRightContinuous W

variable [CompleteSpace G]

/-- **Uniform tails over bounded integrands.** The supremum of
`P (ε < sup_{t ≤ T} ‖∫_{(⊥, t]} B(V, dX)‖)` over the predictable processes `V` bounded by `c` is the
uniform tail of the elementary integrals of the simple processes bounded by `c`. -/
theorem iSup_measure_lt_iSup_eNorm_stochIntegral (hX : B.IsControlledIntegrator X 𝓕 P) (c : ℝ)
    (T : ι) (ε : ℝ≥0∞) :
    ⨆ (V : ι → Ω → E) (_ : IsStronglyPredictable 𝓕 V) (_ : ∀ t ω, ‖V t ω‖ ≤ c),
        P {ω | ε < ⨆ t ≤ T, ‖B.stochIntegral V X 𝓕 P t ω‖ₑ} =
      integralTail B X 𝓕 P c T ε := by
  refine le_antisymm (iSup₂_le fun V _ ↦ iSup_le fun hVc ↦
    measure_lt_iSup_eNorm_stochIntegral_le B hX.aestronglyMeasurable hX.ae_isRightContinuous
      (ae_of_all _ fun ω t _ ↦ hVc t ω) T ε)
    (integralTail_le_iff.2 fun W hW ↦ ?_)
  refine le_iSup₂_of_le ⇑W W.isStronglyPredictable (le_iSup_of_le hW (measure_mono_ae ?_))
  filter_upwards [hX.stochIntegral_simpleProcess W] with ω hω h
  simpa only [hω] using h

/-- For a family of controlled integrators, the integrals of the predictable processes bounded by
`c` converge to `0` uniformly on compacts in probability, uniformly in the integrand, if and only if
the elementary integrals of the simple processes bounded by `c` do. -/
theorem tendsto_iSup_measure_le_iSup_eNorm_stochIntegral_iff {α : Type*} {l : Filter α}
    {X : α → ι → Ω → F} (hX : ∀ a, B.IsControlledIntegrator (X a) 𝓕 P) (c : ℝ) (T : ι) :
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun a ↦
        ⨆ (V : ι → Ω → E) (_ : IsStronglyPredictable 𝓕 V) (_ : ∀ t ω, ‖V t ω‖ ≤ c),
          P {ω | ε ≤ ⨆ t ≤ T, ‖B.stochIntegral V (X a) 𝓕 P t ω‖ₑ}) l (𝓝 0)) ↔
      ∀ ε : ℝ≥0∞, 0 < ε →
        Tendsto (fun a ↦ integralTail B (X a) 𝓕 P c T ε) l (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · refine tendsto_const_nhds.squeeze (h ε hε) (fun _ ↦ zero_le) fun a ↦ ?_
    simp only [← (hX a).iSup_measure_lt_iSup_eNorm_stochIntegral]
    refine iSup₂_mono fun V _ ↦ iSup_mono fun _ ↦ measure_mono fun ω (hω : ε < _) ↦ hω.le
  · obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    exact tendsto_const_nhds.squeeze (h δ hδ) (fun _ ↦ zero_le) fun a ↦
      iSup_measure_le_iSup_eNorm_stochIntegral_le B (hX a).aestronglyMeasurable
        (hX a).ae_isRightContinuous c T hδε

end IsControlledIntegrator

end BoundedIntegrands

end ContinuousLinearMap
