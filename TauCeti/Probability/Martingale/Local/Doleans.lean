/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Stopping
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path

/-!
# Doléans measures and local martingales

Let `A` and `B` be adapted processes with nondecreasing right-continuous paths, and let `A` be
locally integrable: along some localizing sequence, the stopped processes `1_{τ n > ⊥} A^{τ n}` are
integrable at every time. Then `A - B` is a local martingale if and only if the Doléans measures of
`A` and `B` agree on the predictable σ-algebra. In that case `E[∫ H dA] = E[∫ H dB]` for every
nonnegative predictable `H`, where the inner integrals are for the Stieltjes measures of the paths.

A local martingale is a process satisfying
`Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 · P` in the sense of `ProbabilityTheory.Locally`. The measure
`P` is finite. The time index may have gaps or a last element, and the filtration need not be
right-continuous nor complete. No integrability is assumed of `B`.

## Main statements

* `MeasureTheory.locally_martingale_sub_iff_trim_doleansMeasureOfMono_eq`: the equivalence.
* `MeasureTheory.doleansMeasureOfMono_eq_of_locally_martingale`: if `A - B` is a local martingale,
  then the Doléans measures agree on every predictable set.
* `MeasureTheory.lintegral_lintegral_stieltjesMeasureOfMono_eq_of_locally_martingale` and
  `MeasureTheory.integral_integral_stieltjesMeasureOfMono_eq_of_locally_martingale`: if `A - B` is a
  local martingale, then `E[∫ H dA] = E[∫ H dB]` for predictable `H`, nonnegative or integrable.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Doleans.lean` by Rémy Degenne, declarations
`doleansMeasureOfMono_eq_of_isLocalMartingale` and
`isLocalMartingale_sub_of_doleansMeasureOfMono_eq`. There `B` is also assumed to be locally
integrable, and the filtration to be right-continuous in the first result.

## References

* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter V.
* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, Springer, 2003, Chapter I,
  §3b.
-/

public section

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} {A B : ι → Ω → ℝ}

/-- Stopping preserves adaptedness together with the monotonicity and the right continuity of the
paths. -/
private theorem StronglyAdapted.stopIndicator_of_monotone (hA : StronglyAdapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stopIndicator τ A) ∧ (∀ ω, Monotone (stopIndicator τ A · ω)) ∧
      ∀ ω, IsRightContinuous (stopIndicator τ A · ω) := by
  refine ⟨(isStable_iff_stopIndicator.1 𝓕.isStable_isStronglyProgressive A
    (hA.isStronglyProgressive_of_isRightContinuous hA_rc) τ hτ).stronglyAdapted, fun ω ↦ ?_,
    isStable_iff_stopIndicator.1 𝓕.isStable_isRightContinuous A hA_rc τ hτ⟩
  rw [stopIndicator_def]
  exact (hA_mono ω).stoppedProcess_indicator _

/-- Stopping an adapted process with nondecreasing right-continuous paths which is integrable at
every time gives a process which is integrable at every time. -/
theorem StronglyAdapted.integrable_stopIndicator_of_monotone (hA : StronglyAdapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (A t) P) (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    Integrable (stopIndicator τ A t) P := by
  refine ((hA_int ⊥).abs.add (hA_int t).abs).mono'
    (((hA.stopIndicator_of_monotone hA_mono hA_rc hτ).1 t).mono (𝓕.le t)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, stopIndicator_apply]
  split_ifs with h
  · have hs : (min (t : WithTop ι) (τ ω)).untopA ≤ t := by
      rw [WithTop.untopA_eq_untop (by simp), WithTop.untop_le_iff]
      exact min_le_left _ _
    exact (abs_le_max_abs_abs (hA_mono ω bot_le) (hA_mono ω hs)).trans
      (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  · simpa using add_nonneg (abs_nonneg (A ⊥ ω)) (abs_nonneg (A t ω))

variable [CompactIccSpace ι] [IsFiniteMeasure P]

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths, `A` is locally integrable
and `A - B` is a local martingale, then the Doléans measures of `A` and `B` agree on the predictable
σ-algebra. -/
theorem trim_doleansMeasureOfMono_eq_of_locally_martingale
    (hAB : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (A - B) P)
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 A P)
    (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  obtain ⟨σ, hσ, hσA⟩ := locally_iff_stopIndicator.1 hA_int
  obtain ⟨ρ, hρ, hρAB⟩ := locally_iff_stopIndicator.1 hAB
  refine (Measure.trim_doleansMeasureOfMono_eq_iff_stopIndicator (hσ.min hρ)
    (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc
    (fun t ↦ ((hB t).mono (𝓕.le t)).measurable) hB_mono hB_rc).2 fun n ↦ ?_
  have hσn := hσ.isStoppingTime n
  have hρn := hρ.isStoppingTime n
  obtain ⟨hA', hA'_mono, hA'_rc⟩ := hA.stopIndicator_of_monotone hA_mono hA_rc (hσn.min hρn)
  obtain ⟨-, hB'_mono, hB'_rc⟩ := hB.stopIndicator_of_monotone hB_mono hB_rc (hσn.min hρn)
  -- `A` stopped at `min (σ n) (ρ n)` is integrable, since `A` stopped at `σ n` is
  have h_int (t : ι) : Integrable (stopIndicator (min (σ n) (ρ n)) A t) P := by
    obtain ⟨hA'', hA''_mono, hA''_rc⟩ := hA.stopIndicator_of_monotone hA_mono hA_rc hσn
    have h := hA''.integrable_stopIndicator_of_monotone hA''_mono hA''_rc (hσA n) hρn t
    rwa [stopIndicator_stopIndicator, inf_comm] at h
  -- `A - B` stopped at `min (σ n) (ρ n)` is a martingale, since `A - B` stopped at `ρ n` is
  have hM : Martingale (stopIndicator (min (σ n) (ρ n)) A - stopIndicator (min (σ n) (ρ n)) B)
      𝓕 P := by
    have h_prog := isStable_iff_stopIndicator.1 𝓕.isStable_isStronglyProgressive _
      ((hA.sub hB).isStronglyProgressive_of_isRightContinuous
        fun ω ↦ (hA_rc ω).sub (hB_rc ω)) _ hρn
    have h_rc := isStable_iff_stopIndicator.1 𝓕.isStable_isRightContinuous (A - B)
      (fun ω ↦ (hA_rc ω).sub (hB_rc ω)) _ hρn
    have h := (hρAB n).stopIndicator h_prog (ae_of_all _ h_rc) hσn
    rwa [stopIndicator_stopIndicator, stopIndicator_sub] at h
  exact hM.trim_doleansMeasureOfMono_eq (fun t ↦ ((hA' t).mono (𝓕.le t)).measurable) hA'_mono
    hA'_rc (fun t ↦ (h_int t).sub (h_int ⊥)) hB'_mono hB'_rc

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths, `A` is locally integrable
and the Doléans measures of `A` and `B` agree on the predictable σ-algebra, then `A - B` is a local
martingale. -/
theorem locally_martingale_sub_of_trim_doleansMeasureOfMono_eq
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod)
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 A P)
    (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (A - B) P := by
  classical
  obtain ⟨σ, hσ, hσA⟩ := locally_iff_stopIndicator.1 hA_int
  -- cut the localizing sequence off outside the event on which `A ⊥ - B ⊥` is bounded by `n`
  let E (n : ℕ) : Set Ω := {ω | ‖A ⊥ ω - B ⊥ ω‖ ≤ n}
  have hρ := hσ.piecewise_bot (A := E)
    (fun n ↦ ((hA ⊥).sub (hB ⊥)).norm.measurable measurableSet_Iic)
    ((monotone_preimage (f := fun ω ↦ ‖A ⊥ ω - B ⊥ ω‖)).comp Nat.mono_cast.Iic)
    (ae_of_all _ fun ω ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖A ⊥ ω - B ⊥ ω‖)
  refine locally_iff_stopIndicator.2 ⟨_, hρ, fun n ↦ ?_⟩
  have h_trim := (Measure.trim_doleansMeasureOfMono_eq_iff_stopIndicator hρ
    (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc
    (fun t ↦ ((hB t).mono (𝓕.le t)).measurable) hB_mono hB_rc).1 h n
  have hρn := hρ.isStoppingTime n
  have hρσ : (E n).piecewise (σ n) (fun _ ↦ ⊥) ≤ σ n := by
    intro ω
    by_cases hω : ω ∈ E n <;> simp [hω]
  have hρE {ω : Ω} (hω : ⊥ < (E n).piecewise (σ n) (fun _ ↦ ⊥) ω) : ‖A ⊥ ω - B ⊥ ω‖ ≤ n := by
    by_contra hωE
    simp [piecewise_eq_of_notMem (E n) _ _ hωE] at hω
  generalize (E n).piecewise (σ n) (fun _ ↦ ⊥) = ρ at h_trim hρn hρσ hρE ⊢
  obtain ⟨hA', hA'_mono, hA'_rc⟩ := hA.stopIndicator_of_monotone hA_mono hA_rc hρn
  obtain ⟨hB', hB'_mono, hB'_rc⟩ := hB.stopIndicator_of_monotone hB_mono hB_rc hρn
  have h_int (t : ι) : Integrable (stopIndicator ρ A t) P := by
    obtain ⟨hA'', hA''_mono, hA''_rc⟩ :=
      hA.stopIndicator_of_monotone hA_mono hA_rc (hσ.isStoppingTime n)
    have h := hA''.integrable_stopIndicator_of_monotone hA''_mono hA''_rc (hσA n) hρn t
    rwa [stopIndicator_stopIndicator, inf_eq_left.2 hρσ] at h
  have h_bot : Integrable (stopIndicator ρ A ⊥ - stopIndicator ρ B ⊥) P := by
    refine .of_bound (((hA' ⊥).sub (hB' ⊥)).mono (𝓕.le ⊥)).aestronglyMeasurable n
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ⊥ < ρ ω
    · simpa [hω] using hρE hω
    · simp [hω]
  rw [stopIndicator_sub]
  exact martingale_sub_of_trim_doleansMeasureOfMono_eq h_trim hA' hA'_mono hA'_rc
    (fun t ↦ (h_int t).sub (h_int ⊥)) hB' hB'_mono hB'_rc h_bot

/-- **Doléans measures and local martingales.** If `A` and `B` are adapted with nondecreasing
right-continuous paths and `A` is locally integrable, then `A - B` is a local martingale if and only
if the Doléans measures of `A` and `B` agree on the predictable σ-algebra. -/
theorem locally_martingale_sub_iff_trim_doleansMeasureOfMono_eq
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 A P)
    (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (A - B) P ↔
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod :=
  ⟨fun h ↦ trim_doleansMeasureOfMono_eq_of_locally_martingale h hA hA_mono hA_rc hA_int hB hB_mono
      hB_rc,
    fun h ↦ locally_martingale_sub_of_trim_doleansMeasureOfMono_eq h hA hA_mono hA_rc hA_int hB
      hB_mono hB_rc⟩

section Consequences

variable (hAB : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (A - B) P)
  (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
  (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_int : Locally (fun Y ↦ ∀ t, Integrable (Y t) P) 𝓕 A P)
  (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
  (hB_rc : ∀ ω, IsRightContinuous (B · ω))

include hAB hA hA_mono hA_rc hA_int hB hB_mono hB_rc

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths, `A` is locally integrable
and `A - B` is a local martingale, then the Doléans measures of `A` and `B` agree on every
predictable set. -/
theorem doleansMeasureOfMono_eq_of_locally_martingale {S : Set (ι × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S) :
    P.doleansMeasureOfMono A S = P.doleansMeasureOfMono B S := by
  rw [← trim_measurableSet_eq 𝓕.predictable_le_prod hS,
    trim_doleansMeasureOfMono_eq_of_locally_martingale hAB hA hA_mono hA_rc hA_int hB hB_mono hB_rc,
    trim_measurableSet_eq _ hS]

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths, `A` is locally integrable
and `A - B` is a local martingale, then `E[∫ H dA] = E[∫ H dB]` for every nonnegative predictable
`H`. Both sides may be infinite. -/
theorem lintegral_lintegral_stieltjesMeasureOfMono_eq_of_locally_martingale {H : ι → Ω → ℝ≥0∞}
    (hH : Measurable[𝓕.predictable] (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P :=
  Measure.lintegral_lintegral_stieltjesMeasureOfMono_eq_of_trim_eq _
    (trim_doleansMeasureOfMono_eq_of_locally_martingale hAB hA hA_mono hA_rc hA_int hB hB_mono
      hB_rc)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hB t).mono (𝓕.le t)).measurable) hB_mono hB_rc)
    hH

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths, `A` is locally integrable
and `A - B` is a local martingale, then `E[∫ H dA] = E[∫ H dB]` for every predictable `H` which is
integrable for the Doléans measure of `A`. -/
theorem integral_integral_stieltjesMeasureOfMono_eq_of_locally_martingale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ι → Ω → E}
    (hH : IsStronglyPredictable 𝓕 H)
    (hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono A)) :
    ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P :=
  Measure.integral_integral_stieltjesMeasureOfMono_eq_of_trim_eq _
    (trim_doleansMeasureOfMono_eq_of_locally_martingale hAB hA hA_mono hA_rc hA_int hB hB_mono
      hB_rc)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc)
    (measurable_stieltjesMeasureOfMono (fun t ↦ ((hB t).mono (𝓕.le t)).measurable) hB_mono hB_rc)
    hH.stronglyMeasurable_uncurry hH_int

end Consequences

end MeasureTheory
