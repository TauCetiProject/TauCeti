/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Completion
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty

/-!
# Martingales under null augmentation

A martingale remains a martingale after completing the ambient measure and adjoining all
ambient null sets to its filtration. For an originally strongly adapted process the converse
also holds. No path regularity or right continuity of the filtration is needed for this step.

Native local martingales lift using the very same localizing sequence and the same
initial-time indicators. In particular, no integrability or literal adaptation of the
original local process is inferred or required: only its native stopped stages are lifted.
This is the completion step in passing from raw to usual stochastic bases; taking the
right-continuous hull is a separate operation.

Adjoining only the null events which are measurable in the ambient space also preserves martingales
and native local martingales. It changes neither the ambient measurable space nor the measure. Every
process indistinguishable from a native local martingale is one on the filtration so obtained.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Chapter 1, §2.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.MeasureTheory

namespace MeasureTheory

variable {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section Preorder

variable [Preorder ι]

/-- Conditional expectation on a null-augmented filtration under the completed measure
agrees almost everywhere with conditional expectation on the original filtration. -/
theorem Filtration.condExp_nullAugment_completion (ℱ : Filtration ι mΩ) (s : ι)
    {f : Ω → E} :
    @condExp (NullMeasurableSpace Ω P) E (ℱ.nullAugment P s) _ _ _ P.completion f
      =ᵐ[P.completion] @condExp Ω E (ℱ s) mΩ _ _ P f := by
  -- NullMeasurableSpace Ω P is definitionally Ω, with measurable-space instance
  -- eventuallyMeasurableSpace mΩ (ae P), exactly the ambient space of nullAugment.
  -- This identifies the left side with the completion lemma's left side, not with
  -- conditional expectation under mΩ. The a.e. filter is transported by ae_completion.
  rw [Filtration.nullAugment_apply, P.ae_completion]
  exact condExp_eventuallyMeasurableSpace_completion (μ := P) (ℱ.le s)

variable {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- A martingale lifts to the null-augmented filtration on the completed ambient space. -/
theorem Martingale.nullAugment (hX : Martingale X ℱ P) :
    @Martingale (NullMeasurableSpace Ω P) E ι _ _ _ _
      (fun t (ω : NullMeasurableSpace Ω P) => X t ω) (ℱ.nullAugment P) P.completion := by
  -- The carrier tag changes only the ambient measurable-space instance, not X t.
  -- Strong measurability names its σ-algebra explicitly, so mono transports it
  -- along le_nullAugment without any additional carrier map.
  refine ⟨fun t => (hX.stronglyMeasurable t).mono (ℱ.le_nullAugment P t), ?_⟩
  intro s t hst
  refine (ℱ.condExp_nullAugment_completion s).trans ?_
  rw [P.ae_completion]
  exact hX.condExp_ae_eq hst

/-- For a process strongly adapted to the original filtration, null augmentation neither
creates nor destroys the martingale property. Original adaptation is essential to the
reverse implication on an incomplete basis. -/
@[simp]
theorem StronglyAdapted.martingale_nullAugment_iff (hX : StronglyAdapted ℱ X) :
    @Martingale (NullMeasurableSpace Ω P) E ι _ _ _ _
      (fun t (ω : NullMeasurableSpace Ω P) => X t ω) (ℱ.nullAugment P) P.completion ↔
      Martingale X ℱ P := by
  -- Keep the original adaptation hX: no descent of strong measurability from the
  -- augmented σ-algebra is used. As above, the carrier tag leaves X unchanged.
  refine ⟨fun h => ⟨hX, fun {s t} hst => ?_⟩, Martingale.nullAugment⟩
  have hce := ℱ.condExp_nullAugment_completion (P := P) s (f := X t)
  have heq := hce.symm.trans (h.condExp_ae_eq hst)
  rwa [P.ae_completion] at heq

/-- A martingale remains a martingale when the null events which are measurable in the ambient space
are adjoined to its filtration. The ambient measurable space and the measure do not change. -/
theorem Martingale.ambientNullAugmentation (hX : Martingale X ℱ P) :
    Martingale X (Filtration.ambientNullAugmentation P ℱ) P :=
  ⟨fun t ↦ (hX.stronglyMeasurable t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t),
    fun {s _} hst ↦ (condExp_ae_eq_of_forall_exists_ae_eq
      ((Filtration.ambientNullAugmentation P).le_closure ℱ s) (Filtration.le _ s) fun A hA ↦
        ((Filtration.measurableSet_ambientNullAugmentation_iff P ℱ s A).1 hA).2).trans
      (hX.condExp_ae_eq hst)⟩

end Preorder

end MeasureTheory

namespace ProbabilityTheory.Locally

variable {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- A native local martingale lifts to the null-augmented filtration under the completed
measure, without any path regularity or initial moment assumption. The original localizers
and the native indicator of a positive localizing time are preserved. -/
theorem martingale_nullAugment (hX : Locally (fun Y => Martingale Y ℱ P) ℱ X P) :
    @Locally ι (NullMeasurableSpace Ω P) E _ _ _ _ _ _
      (fun Y => Martingale Y (ℱ.nullAugment P) P.completion) (ℱ.nullAugment P)
      (fun t (ω : NullMeasurableSpace Ω P) => X t ω) P.completion := by
  obtain ⟨τ, hτ, hM⟩ := hX
  -- The carrier tag is definitionally Ω: τ and its stopping events are unchanged.
  -- Neither stoppedProcess nor the positive-time indicator uses an ambient measurable
  -- space, so lifting their inputs gives definitionally the same pointwise process.
  -- Only event measurability changes via le_nullAugment; transport the a.e. localizer
  -- properties separately using ae_completion.
  refine ⟨τ, ⟨⟨fun n t => ?_, ?_⟩, ?_⟩, fun n => (hM n).nullAugment⟩
  · exact ℱ.le_nullAugment P t _ (hτ.isStoppingTime n t)
  · exact P.ae_completion.symm ▸ hτ.tendsto_top
  · exact P.ae_completion.symm ▸ hτ.mono

/-- A native local martingale remains one when the null events which are measurable in the ambient
space are adjoined to its filtration. Neither path regularity nor adaptedness of the process is
assumed. -/
theorem martingale_ambientNullAugmentation (hX : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P) :
    Locally (fun Y ↦ Martingale Y (Filtration.ambientNullAugmentation P ℱ) P)
      (Filtration.ambientNullAugmentation P ℱ) X P := by
  -- the localizing sequence of the original filtration also localizes on the larger one
  obtain ⟨τ, hτ, hM⟩ := hX
  exact ⟨τ, hτ.mono_filtration ((Filtration.ambientNullAugmentation P).le_closure ℱ),
    fun n ↦ (hM n).ambientNullAugmentation⟩

/-- A process indistinguishable from a native local martingale is a native local martingale for the
filtration with the ambient-measurable null events adjoined. Neither process need be adapted or have
regular paths. -/
theorem martingale_ambientNullAugmentation_of_indist {Y : ι → Ω → E}
    (hX : Locally (fun U ↦ Martingale U ℱ P) ℱ X P) (hXY : X ≡ᵐ[P] Y) :
    Locally (fun U ↦ Martingale U (Filtration.ambientNullAugmentation P ℱ) P)
      (Filtration.ambientNullAugmentation P ℱ) Y P := by
  -- the localizing times are set to the initial time on a null event `N` which contains all sample
  -- points where the two processes differ
  obtain ⟨τ, hτ, hM⟩ := locally_iff_stopIndicator.1 hX.martingale_ambientNullAugmentation
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hXY)
  have hNt (t : ι) : MeasurableSet[Filtration.ambientNullAugmentation P ℱ t] Nᶜ :=
    (Filtration.measurableSet_ambientNullAugmentation_of_null P ℱ t hNm hN0).compl
  have hNae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  refine hτ.locally_of_indicator (A := fun _ ↦ Nᶜ) (fun _ ↦ hNt ⊥) monotone_const
    (hNae.mono fun _ h ↦ .of_forall fun _ ↦ h) fun n ↦ ?_
  have heq (t : ι) : Nᶜ.indicator (stopIndicator (τ n) Y t) =
      Nᶜ.indicator (stopIndicator (τ n) X t) := by
    refine Set.indicator_congr fun ω hω ↦ ?_
    have h : ∀ t, X t ω = Y t ω := not_not.1 fun h ↦ hω (hN h)
    simp only [stopIndicator_apply, h]
  simp only [heq]
  refine (hM n).congr (fun t ↦ ((hM n).stronglyMeasurable t).indicator (hNt t)) fun t ↦ ?_
  filter_upwards [hNae] with ω hω
  rw [Set.indicator_of_mem hω]

end ProbabilityTheory.Locally
