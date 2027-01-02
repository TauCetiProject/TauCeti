/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.ClassD
import TauCeti.Probability.Martingale.ContinuousStopping.Submartingale
import TauCeti.Probability.Process.IntegrableSup.Localization
import TauCeti.Probability.Process.SupremumProcess

/-!
# Local martingales have locally integrable supremum

Throughout, time is a conditionally complete linear order with a least element, a second-countable
order topology and a σ-algebra containing the open sets, and the measure is σ-finite on the
filtration.

A local martingale with values in a Banach space has locally integrable supremum
(`TauCeti.HasLocallyIntegrableSup`): along a localizing sequence, `sup_{s ≤ t} ‖M s‖` is integrable
at every time `t`. The localized martingale and all its values up to time `t` are thus dominated by
one integrable random variable.

The same holds for real local submartingales, and for real submartingales with right-continuous
paths. The filtration need be neither right-continuous nor complete. Each of these
processes is, locally, a strongly adapted right-continuous process with almost surely finite running
suprema and integrable values at bounded stopping times, so
`ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue` applies. For local
martingales this goes through class DL, as martingales with right-continuous paths are of class DL.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup`: a local martingale has locally
  integrable supremum.
* `ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup`: so does a real local
  submartingale.
* `MeasureTheory.Submartingale.hasLocallyIntegrableSup`: so does a real submartingale with
  right-continuous paths.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter VII.

## Provenance

The statements `Submartingale.hasLocallyIntegrableSup` and
`IsLocalSubmartingale.hasLocallyIntegrableSup` follow the declarations of the same names in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn, Yongxi Lin,
Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying. There the measure is finite and the
filtration satisfies the usual conditions. No code was copied.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TopologicalSpace

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup E] {X : ι → Ω → E}

/-! ### Submartingales -/

omit [MeasurableSpace ι] [OpensMeasurableSpace ι] in
/-- A real submartingale with right-continuous paths is strongly adapted, has almost surely finite
running suprema and is integrable at bounded stopping times. -/
private lemma submartingale_criterion {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyAdapted 𝓕 X ∧ (∀ ω, IsRightContinuous (X · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ⊤) ∧
      ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
        Integrable (stoppedValue X τ) P := by
  have hbot (τ : Ω → WithTop ι) : ∀ᵐ ω ∂P, ((⊥ : ι) : WithTop ι) ≤ τ ω :=
    ae_of_all _ fun _ ↦ bot_le
  have hint (τ : Ω → WithTop ι) (T : ι) (hτ : IsStoppingTime 𝓕 τ) (hτT : ∀ ω, τ ω ≤ T) :
      Integrable (stoppedValue X τ) P :=
    hX.integrable_stoppedValue_of_ae_isRightContinuous (ae_of_all _ hc) hτ (hbot τ)
      (ae_of_all _ hτT)
  refine ⟨hX.stronglyAdapted, hc,
    hX.stronglyAdapted.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le (ae_of_all _ hc) fun T ↦
      ⟨(2 * (∫ ω, (X T ω)⁺ ∂P) - ∫ ω, X ⊥ ω ∂P).toNNReal, fun τ hτ hτT _ ↦ ?_⟩, hint⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint τ T hτ hτT), ENNReal.ofNNReal_toNNReal]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal <| hX.integral_abs_stoppedValue_le_of_ae_isRightContinuous
    (ae_of_all _ hc) hτ (hbot τ) (ae_of_all _ hτT)

/-- A real submartingale with right-continuous paths has locally integrable supremum, for a
σ-finite filtration. The paths need no left limits, and the filtration need be neither
right-continuous nor complete. -/
theorem MeasureTheory.Submartingale.hasLocallyIntegrableSup {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hc : ∀ ω, IsRightContinuous (X · ω)) :
    HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue <|
    .of_prop (submartingale_criterion hX hc)

/-- A real local submartingale has locally integrable supremum, for a σ-finite filtration. The
filtration need be neither right-continuous nor complete. -/
theorem ProbabilityTheory.IsLocalSubmartingale.hasLocallyIntegrableSup {X : ι → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) : HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue <|
    (isLocalSubmartingale_iff.1 hX).mono fun _ hY ↦
      submartingale_criterion hY.1 fun ω ↦ (hY.2 ω).isRightContinuous

/-! ### Local martingales -/

/-- **A local martingale has locally integrable supremum.** Its values are in a Banach space, the
filtration is σ-finite, and it need be neither right-continuous nor complete. -/
theorem ProbabilityTheory.IsLocalMartingale.hasLocallyIntegrableSup [NormedSpace ℝ E]
    [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P) : HasLocallyIntegrableSup X 𝓕 P :=
  Locally.hasLocallyIntegrableSup_of_isClassDL <|
    (isLocalMartingale_iff.1 hX).mono fun _ hY ↦
      ⟨hY.1.stronglyAdapted, fun ω ↦ (hY.2 ω).isRightContinuous,
        hY.1.isClassDL_of_ae_isRightContinuous
          (ae_of_all _ fun ω ↦ (hY.2 ω).isRightContinuous)⟩
