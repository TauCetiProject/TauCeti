/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Compensator.Basic
public import TauCeti.Probability.Process.Stieltjes.Stopping
import TauCeti.Probability.Martingale.Local.Doleans
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Predictable.Basic

/-!
# The compensator is the dual predictable projection

Let `A` be an adapted real process with nondecreasing right-continuous paths, and let `C` be a
compensator of `A` whose paths are nondecreasing
(`ProbabilityTheory.IsPredictableCompensator A C 𝓕 P`). Then the Doléans measures of `A` and `C`
agree on the predictable σ-algebra or, equivalently, `E[∫ H dA] = E[∫ H dC]` for every nonnegative
predictable `H`, where the inner integrals are for the Stieltjes measures of the paths. Conversely,
if `A` has locally integrable variation and `C` is predictable with nondecreasing right-continuous
paths and `C ⊥ = 0`, then each of these two properties implies that `C` is a compensator of `A`.

The measure `P` is finite. The time index is linearly ordered with a least element; it may have gaps
or a last element, and the filtration need be neither right-continuous nor complete. The initial
value `A ⊥` need not be integrable, since Doléans measures do not charge `{⊥} × Ω` and compensators
vanish at `⊥`.

Local integrability of the variation only has to be known for one of the two processes: the expected
variation of a process stopped at `τ` is the Doléans mass of the predictable set
`{(t, ω) | t ≤ τ ω}`, so it is the same for `A` and `C` as soon as their Doléans measures agree on
predictable sets
(`MeasureTheory.locally_lintegral_eVariationOn_lt_top_of_trim_doleansMeasureOfMono_eq`).

## Main statements

* `ProbabilityTheory.IsPredictableCompensator.trim_doleansMeasureOfMono_eq`: the Doléans measures of
  `A` and `C` agree on the predictable σ-algebra.
* `ProbabilityTheory.IsPredictableCompensator.lintegral_lintegral_stieltjesMeasureOfMono_eq` and
  `ProbabilityTheory.IsPredictableCompensator.integral_integral_stieltjesMeasureOfMono_eq`:
  `E[∫ H dA] = E[∫ H dC]` for predictable `H`, nonnegative or integrable.
* `ProbabilityTheory.isPredictableCompensator_iff_trim_doleansMeasureOfMono_eq` and
  `ProbabilityTheory.isPredictableCompensator_iff_forall_lintegral_lintegral_eq`: these properties
  characterize the compensators with nondecreasing paths.

## Provenance

The statements `trim_doleansMeasureOfMono_eq`, `doleansMeasureOfMono_eq` and
`lintegral_lintegral_stieltjesMeasureOfMono_eq` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Doleans.lean` by Rémy Degenne, declarations
`HasLocallyIntegrableVariation.trim_doleansMeasureOfMono_compensator`,
`HasLocallyIntegrableVariation.doleansMeasureOfMono_compensator` and
`HasLocallyIntegrableVariation.lintegral_lintegral_compensator`. There the variation of `A` is
assumed to be locally integrable and the filtration to be right-continuous.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 14.7 and
  15.2–15.3.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter V, 5.20–5.21.
* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, second edition, Springer,
  2003, Chapter I, §3b.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [CompactIccSpace ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B C : ι → Ω → ℝ}

/-! ### Local integrability of the variation -/

/-- Consider two adapted processes with nondecreasing right-continuous paths whose Doléans measures
agree on the predictable σ-algebra. If one of them has locally integrable variation, then so does
the other, along the same localizing sequences. -/
theorem MeasureTheory.locally_lintegral_eVariationOn_lt_top_of_trim_doleansMeasureOfMono_eq
    [SFinite P]
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod)
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 A P)
    (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 B P := by
  obtain ⟨τ, hτ, h_int⟩ := locally_iff_stopIndicator.1 hA_int
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  -- The expected variation of a stopped process `Y` is the total mass of its Doléans measure.
  have h_mass {X : ι → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (hX_mono : ∀ ω, Monotone (X · ω))
      (hX_rc : ∀ ω, IsRightContinuous (X · ω)) :
      ∫⁻ ω, eVariationOn (stopIndicator (τ n) X · ω) univ ∂P
        = (P.doleansMeasureOfMono (stopIndicator (τ n) X)).trim 𝓕.predictable_le_prod univ := by
    have hY (t : ι) : Measurable (stopIndicator (τ n) X t) :=
      ((hX.stopIndicator hX_rc (hτ.isStoppingTime n) t).mono (𝓕.le t)).measurable
    have hY_mono (ω : Ω) : Monotone (stopIndicator (τ n) X · ω) := (hX_mono ω).stopIndicator
    have hY_rc (ω : Ω) : IsRightContinuous (stopIndicator (τ n) X · ω) := (hX_rc ω).stopIndicator
    rw [trim_measurableSet_eq _ .univ]
    apply le_antisymm
    · rw [Measure.doleansMeasureOfMono_apply
        (measurable_stieltjesMeasureOfMono hY hY_mono hY_rc) .univ]
      refine lintegral_mono fun ω ↦ ?_
      rw [eVariationOn.eq_biSup_inter_Icc]
      refine iSup₂_le fun p hp ↦ ?_
      rw [((hY_mono ω).monotoneOn univ).eVariationOn_eq hp.1 hp.2.1,
        ← (hY_mono ω).stieltjesMeasureOfMono_Ioc (hY_rc ω)]
      exact measure_mono (subset_univ _)
    · rw [Measure.doleansMeasureOfMono_univ_eq_iSup hY hY_mono hY_rc]
      refine iSup_le fun t ↦ lintegral_mono fun ω ↦ ?_
      rw [← ((hY_mono ω).monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _)]
      exact eVariationOn.mono _ (subset_univ _)
  have h_trim := (Measure.trim_doleansMeasureOfMono_eq_iff_stopIndicator hτ
    (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc
    (fun t ↦ ((hB t).mono (𝓕.le t)).measurable) hB_mono hB_rc).1 h n
  have h_lt := h_int n
  rwa [h_mass hA hA_mono hA_rc, h_trim, ← h_mass hB hB_mono hB_rc] at h_lt

namespace ProbabilityTheory

/-! ### Doléans measures of a process and of its compensator -/

variable [IsFiniteMeasure P]

namespace IsPredictableCompensator

variable (hC : IsPredictableCompensator A C 𝓕 P) (hA : StronglyAdapted 𝓕 A)
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hC_mono : ∀ ω, Monotone (C · ω))

include hC hA hA_mono hA_rc hC_mono

/-- **The compensator is the dual predictable projection.** Let `A` be an adapted process with
nondecreasing right-continuous paths. If `C` is a compensator of `A` with nondecreasing paths, then
the Doléans measures of `A` and `C` agree on the predictable σ-algebra. -/
theorem trim_doleansMeasureOfMono_eq :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono C).trim 𝓕.predictable_le_prod := by
  have hC_rc := hC.hasFiniteVariation.isRightContinuous
  -- `C` is locally integrable, so it plays the role of the locally integrable process.
  refine (trim_doleansMeasureOfMono_eq_of_locally_martingale ?_ hC.stronglyAdapted hC_mono hC_rc
    hC.locally_integrable hA hA_mono hA_rc).symm
  simpa only [neg_sub] using (isLocalMartingale_iff.1 hC.isLocalMartingale_sub.neg).left

/-- Let `A` be an adapted process with nondecreasing right-continuous paths, and let `C` be a
compensator of `A` with nondecreasing paths. Then the Doléans measures of `A` and `C` agree on every
predictable set. -/
theorem doleansMeasureOfMono_eq {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    P.doleansMeasureOfMono A S = P.doleansMeasureOfMono C S := by
  rw [← trim_measurableSet_eq 𝓕.predictable_le_prod hS,
    hC.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hC_mono, trim_measurableSet_eq _ hS]

/-- Let `A` be an adapted process with nondecreasing right-continuous paths, and let `C` be a
compensator of `A` with nondecreasing paths. Then `E[∫ H dA] = E[∫ H dC]` for every nonnegative
predictable `H`. Both sides may be infinite. -/
theorem lintegral_lintegral_stieltjesMeasureOfMono_eq {H : ι → Ω → ℝ≥0∞}
    (hH : Measurable[𝓕.predictable] (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (C · ω) ∂P :=
  Measure.lintegral_lintegral_stieltjesMeasureOfMono_eq_of_trim_eq _
    (hC.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hC_mono)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hC.stronglyAdapted t).mono (𝓕.le t)).measurable)
      hC_mono hC.hasFiniteVariation.isRightContinuous) hH

/-- Let `A` be an adapted process with nondecreasing right-continuous paths, and let `C` be a
compensator of `A` with nondecreasing paths. Then `E[∫ H dA] = E[∫ H dC]` for every vector-valued
predictable `H` which is integrable for the Doléans measure of `A`. -/
theorem integral_integral_stieltjesMeasureOfMono_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : ι → Ω → E} (hH : IsStronglyPredictable 𝓕 H)
    (hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono A)) :
    ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (C · ω) ∂P :=
  Measure.integral_integral_stieltjesMeasureOfMono_eq_of_trim_eq _
    (hC.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hC_mono)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hC.stronglyAdapted t).mono (𝓕.le t)).measurable)
      hC_mono hC.hasFiniteVariation.isRightContinuous) hH.stronglyMeasurable_uncurry hH_int

/-- Let `A` be an adapted process with nondecreasing right-continuous paths, and let `C` be a
compensator of `A` with nondecreasing paths. Then `E[A t - A ⊥] = E[C t]`. Both sides may be
infinite. -/
theorem lintegral_ofReal_sub_bot_eq (t : ι) :
    ∫⁻ ω, ENNReal.ofReal (A t ω - A ⊥ ω) ∂P = ∫⁻ ω, ENNReal.ofReal (C t ω) ∂P := by
  have hC_rc := hC.hasFiniteVariation.isRightContinuous
  have h := hC.doleansMeasureOfMono_eq hA hA_mono hA_rc hC_mono
    (measurableSet_predictable_Iic_prod t (ℱ := 𝓕) (A := univ) .univ)
  rw [Measure.doleansMeasureOfMono_prod (measurable_stieltjesMeasureOfMono
      (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc) measurableSet_Iic .univ,
    Measure.doleansMeasureOfMono_prod (measurable_stieltjesMeasureOfMono
      (fun t ↦ ((hC.stronglyAdapted t).mono (𝓕.le t)).measurable) hC_mono hC_rc)
      measurableSet_Iic .univ, setLIntegral_univ, setLIntegral_univ] at h
  simpa only [(hA_mono _).stieltjesMeasureOfMono_Iic (hA_rc _),
    (hC_mono _).stieltjesMeasureOfMono_Iic (hC_rc _), hC.bot_eq_zero, Pi.zero_apply, sub_zero]
    using h

/-- An adapted process with nondecreasing right-continuous paths which has a compensator with
nondecreasing paths has locally integrable variation. -/
theorem locally_lintegral_eVariationOn_left_lt_top :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 A P :=
  locally_lintegral_eVariationOn_lt_top_of_trim_doleansMeasureOfMono_eq
    (hC.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hC_mono).symm hC.stronglyAdapted hC_mono
    hC.hasFiniteVariation.isRightContinuous hC.locally_lintegral_eVariationOn_lt_top hA hA_mono
    hA_rc

end IsPredictableCompensator

/-! ### Characterization of the compensator -/

section Characterization

variable (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
  (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_int : Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 A P)
  (hC : IsStronglyPredictable 𝓕 C) (hC_mono : ∀ ω, Monotone (C · ω))
  (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_bot : C ⊥ = 0)

include hA hA_mono hA_rc hA_int hC hC_mono hC_rc hC_bot

/-- Let `A` be adapted, with nondecreasing right-continuous paths and locally integrable variation,
and let `C` be predictable, with nondecreasing right-continuous paths and `C ⊥ = 0`. If the Doléans
measures of `A` and `C` agree on the predictable σ-algebra, then `C` is a compensator of `A`. The
local integrability of the variation of `C` is a conclusion, not a hypothesis. -/
theorem isPredictableCompensator_of_trim_doleansMeasureOfMono_eq
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono C).trim 𝓕.predictable_le_prod) :
    IsPredictableCompensator A C 𝓕 P := by
  have hC_adapted : StronglyAdapted 𝓕 C := hC.stronglyMeasurable_apply
  have hC_fv := hasFiniteVariation_of_monotone hC_mono hC_rc
  have hC_int := locally_lintegral_eVariationOn_lt_top_of_trim_doleansMeasureOfMono_eq h hA hA_mono
    hA_rc hA_int hC_adapted hC_mono hC_rc
  -- `C` is a compensator of itself, hence locally integrable at every time.
  have hCC : IsPredictableCompensator C C 𝓕 P := by
    have h_sub : C - (fun _ ↦ C ⊥) = C := by
      ext t ω
      simp [hC_bot]
    simpa only [h_sub] using hC.isPredictableCompensator_sub_bot hC_fv hC_int
  refine ⟨hC, hC_fv, hC_int, hC_bot, ?_⟩
  have hCA := locally_martingale_sub_of_trim_doleansMeasureOfMono_eq h.symm hC_adapted hC_mono
    hC_rc hCC.locally_integrable hA hA_mono hA_rc
  have hA_fv := hasFiniteVariation_of_monotone hA_mono hA_rc
  simpa only [neg_sub] using
    ((isLocalMartingale_iff_locally_martingale (hC_fv.sub hA_fv).isCadlag).2 hCA).neg

/-- **Characterization of the compensator by Doléans measures.** Let `A` be adapted, with
nondecreasing right-continuous paths and locally integrable variation, and let `C` be predictable,
with nondecreasing right-continuous paths and `C ⊥ = 0`. Then `C` is a compensator of `A` if and
only if the Doléans measures of `A` and `C` agree on the predictable σ-algebra. -/
theorem isPredictableCompensator_iff_trim_doleansMeasureOfMono_eq :
    IsPredictableCompensator A C 𝓕 P ↔
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        = (P.doleansMeasureOfMono C).trim 𝓕.predictable_le_prod :=
  ⟨fun h ↦ h.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hC_mono,
    isPredictableCompensator_of_trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hC hC_mono
      hC_rc hC_bot⟩

/-- **Characterization of the compensator as a dual projection.** Let `A` be adapted, with
nondecreasing right-continuous paths and locally integrable variation, and let `C` be predictable,
with nondecreasing right-continuous paths and `C ⊥ = 0`. Then `C` is a compensator of `A` if and
only if `E[∫ H dA] = E[∫ H dC]` for every nonnegative predictable `H`. -/
theorem isPredictableCompensator_iff_forall_lintegral_lintegral_eq :
    IsPredictableCompensator A C 𝓕 P ↔
      ∀ H : ι → Ω → ℝ≥0∞, Measurable[𝓕.predictable] (Function.uncurry H) →
        ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
          = ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (C · ω) ∂P := by
  refine ⟨fun h H hH ↦
    h.lintegral_lintegral_stieltjesMeasureOfMono_eq hA hA_mono hA_rc hC_mono hH, fun h ↦ ?_⟩
  refine isPredictableCompensator_of_trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hC hC_mono
    hC_rc hC_bot (@Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_)
  have hS' := 𝓕.predictable_le_prod S hS
  -- The mass of a predictable set is the integral of its indicator.
  have h_mass {X : ι → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hX_mono : ∀ ω, Monotone (X · ω))
      (hX_rc : ∀ ω, IsRightContinuous (X · ω)) :
      P.doleansMeasureOfMono X S
        = ∫⁻ ω, ∫⁻ t, S.indicator 1 (t, ω) ∂stieltjesMeasureOfMono (X · ω) ∂P := by
    rw [← lintegral_indicator_one hS', Measure.lintegral_doleansMeasureOfMono
      (measurable_stieltjesMeasureOfMono hX hX_mono hX_rc)
      (measurable_one.indicator hS').aemeasurable]
  rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS,
    h_mass (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc,
    h_mass (fun t ↦ ((hC.stronglyMeasurable_apply t).mono (𝓕.le t)).measurable) hC_mono hC_rc]
  exact h (fun t ω ↦ S.indicator 1 (t, ω))
    ((@measurable_one _ _ _ 𝓕.predictable _).indicator hS)

end Characterization

end ProbabilityTheory
