/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ContinuousStopping
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.LocalProperty
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Process.LocalProperty.Path

/-!
# Stopping and iterated localization of right-continuous local martingales

Stopping a martingale at a stopping time gives a martingale if the process is strongly progressive
and its paths are almost surely right-continuous. Bare martingales are not stable: without strong
progressivity, random-time sampling need not even preserve literal adaptation. This file states the
stability of several classes of regular martingales under indicator-stopping, in the sense of
`ProbabilityTheory.IsStable`, and deduces results on two kinds of processes.

* A *local martingale*, `ProbabilityTheory.IsLocalMartingale X ℱ P`, is locally a martingale with
  càdlàg paths. Sums and differences of local martingales are local martingales, and local
  martingales can be stopped. These are the results `ProbabilityTheory.IsLocalMartingale.*`.
* A process `X` is *locally a martingale* if `Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P`, which puts
  no condition on the paths. The results `MeasureTheory.IsStronglyProgressive.*` say that such
  processes can be stopped and localized again, and assume separately that `X` is strongly
  progressive with almost surely right-continuous paths.

The time index is a linear order with a least element and a second-countable order topology. It need
be neither densely ordered nor without a greatest element, so `ℕ`, `ℝ≥0` and compact intervals are
covered.

## Main results

* `MeasureTheory.Filtration.isStable_martingale_isStronglyProgressive_and`: the strongly progressive
  martingales in a stable class of processes with almost surely right-continuous paths form a stable
  class. The instances stated here are the processes whose paths are almost surely right-continuous,
  continuous, or continuous without jumps between consecutive times.
* `MeasureTheory.Filtration.isStable_martingale_isCadlag`: the martingales whose paths are all
  càdlàg form a stable class.
* `ProbabilityTheory.IsLocalMartingale.add`, `ProbabilityTheory.IsLocalMartingale.sub`: sums and
  differences of local martingales are local martingales.
* `ProbabilityTheory.IsLocalMartingale.stopIndicator`: for a local martingale `X` and a stopping
  time `τ`, the process `1_{τ > ⊥} X^τ` is a local martingale.
* `MeasureTheory.IsStronglyProgressive.locally_martingale_stopIndicator` and
  `MeasureTheory.IsStronglyProgressive.locally_martingale_stoppedProcess`: a strongly progressive
  process with almost surely right-continuous paths which is locally a martingale, stopped at any
  stopping time, is locally a martingale.
* `MeasureTheory.IsStronglyProgressive.locally_martingale_of_isPreLocalizingSequence` and
  `MeasureTheory.IsStronglyProgressive.locally_locally_martingale_iff`: on a right-continuous
  filtration, a pre-localizing sequence of martingale stages suffices for such a process to be
  locally a martingale, and being locally locally a martingale is being locally a martingale. Here
  the index is conditionally complete.

No completeness of the filtration or integrability of the initial value is required.

The proofs use the raw-filtration optional sampling theorem in
`TauCeti.Probability.Martingale.ContinuousStopping` and Mathlib's `ProbabilityTheory.IsStable`
and `ProbabilityTheory.Locally`, including their initial-time indicator convention.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §5.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Filtration

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section Progressive

variable [MeasurableSpace ι] [BorelSpace ι]

/-- Let `q` be a stable class of processes whose paths are almost surely right-continuous. The
strongly progressive martingales in `q` are stable under indicator-stopping, on a raw filtration. -/
theorem isStable_martingale_isStronglyProgressive_and (ℱ : Filtration ι mΩ)
    {q : (ι → Ω → E) → Prop} (hq : IsStable ℱ q)
    (hc : ∀ X, q X → ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) :
    IsStable ℱ (fun X ↦ Martingale X ℱ P ∧ IsStronglyProgressive ℱ X ∧ q X) := by
  refine isStable_iff_stopIndicator.mpr fun X ⟨hM, hX⟩ τ hτ ↦ ?_
  exact ⟨hM.stopIndicator hX.1 (hc X hX.2) hτ,
    isStable_iff_stopIndicator.mp (ℱ.isStable_isStronglyProgressive.and hq) X hX τ hτ⟩

/-- Strongly progressive, almost-surely right-continuous martingales are stable under native
indicator-stopping on a raw filtration. -/
theorem isStable_martingale_isStronglyProgressive_ae_isRightContinuous (ℱ : Filtration ι mΩ) :
    IsStable ℱ (fun X : ι → Ω → E ↦ Martingale X ℱ P ∧
      IsStronglyProgressive ℱ X ∧ ∀ᵐ ω ∂P, _root_.IsRightContinuous (X · ω)) :=
  ℱ.isStable_martingale_isStronglyProgressive_and (ℱ.isStable_ae_isRightContinuous P) fun _ ↦ id

/-- Strongly progressive, almost-surely continuous martingales are stable under native
indicator-stopping on a raw filtration. Almost-sure continuity refers to one common event
for the whole path. -/
theorem isStable_martingale_isStronglyProgressive_ae_continuous (ℱ : Filtration ι mΩ) :
    IsStable ℱ (fun X : ι → Ω → E ↦ Martingale X ℱ P ∧
      IsStronglyProgressive ℱ X ∧ ∀ᵐ ω ∂P, Continuous (X · ω)) :=
  ℱ.isStable_martingale_isStronglyProgressive_and (ℱ.isStable_ae_continuous P)
    fun _ h ↦ h.mono fun _ ↦ Continuous.isRightContinuous

/-- Strongly progressive martingales whose paths almost surely have no jumps are stable under native
indicator-stopping on a raw filtration. A path without jumps is continuous and takes the same value
at two consecutive times `s ⋖ t`. The second condition is void on a densely ordered index, and on
`ℕ` it says that the path is constant. -/
theorem isStable_martingale_isStronglyProgressive_ae_continuous_and_covBy (ℱ : Filtration ι mΩ) :
    IsStable ℱ (fun X : ι → Ω → E ↦ Martingale X ℱ P ∧ IsStronglyProgressive ℱ X ∧
      ∀ᵐ ω ∂P, Continuous (X · ω) ∧ ∀ s t, s ⋖ t → X t ω = X s ω) := by
  refine ℱ.isStable_martingale_isStronglyProgressive_and
    (isStable_ae_path (p := fun f ↦ Continuous f ∧ ∀ s t, s ⋖ t → f t = f s)
      ⟨continuous_const, fun _ _ _ ↦ rfl⟩ fun f u _ hf ↦
        ⟨hf.1.comp (continuous_id.min continuous_const), fun s t hst ↦ ?_⟩)
    fun _ h ↦ h.mono fun _ hω ↦ hω.1.isRightContinuous
  rcases le_or_gt u s with hus | hsu
  · simp only [min_eq_right hus, min_eq_right (hus.trans hst.le)]
  · simp only [min_eq_left hsu.le, min_eq_left (hst.ge_of_gt hsu), hf.2 s t hst]

end Progressive

/-- The martingales whose every path is càdlàg are stable under indicator-stopping, on a raw
filtration. They are strongly progressive, since they are adapted and right-continuous. -/
theorem isStable_martingale_isCadlag (ℱ : Filtration ι mΩ) :
    IsStable ℱ (fun X : ι → Ω → E ↦ Martingale X ℱ P ∧ ∀ ω, IsCadlag (X · ω)) := by
  borelize ι
  refine isStable_iff_stopIndicator.mpr fun X ⟨hM, hc⟩ τ hτ ↦ ?_
  have hr : ∀ ω, _root_.IsRightContinuous (X · ω) := fun ω ↦ (hc ω).isRightContinuous
  exact ⟨hM.stopIndicator (hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hr)
      (ae_of_all _ hr) hτ,
    isStable_iff_stopIndicator.mp ℱ.isStable_isCadlag X hc τ hτ⟩

end MeasureTheory.Filtration

namespace ProbabilityTheory.IsLocalMartingale

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι mΩ}
  {X Y : ι → Ω → E}

/-- The sum of two local martingales is a local martingale. No usual conditions are needed. -/
protected theorem add (hX : IsLocalMartingale X ℱ P) (hY : IsLocalMartingale Y ℱ P) :
    IsLocalMartingale (X + Y) ℱ P :=
  isLocalMartingale_iff.2 <| Locally.map₂ ℱ.isStable_martingale_isCadlag
    ℱ.isStable_martingale_isCadlag (isLocalMartingale_iff.1 hX) (isLocalMartingale_iff.1 hY)
    (· + ·) (add_zero 0) fun _ _ h h' ↦ ⟨h.1.add h'.1, fun ω ↦ (h.2 ω).add (h'.2 ω)⟩

/-- The difference of two local martingales is a local martingale. No usual conditions are
needed. -/
protected theorem sub (hX : IsLocalMartingale X ℱ P) (hY : IsLocalMartingale Y ℱ P) :
    IsLocalMartingale (X - Y) ℱ P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- For a local martingale `X` and a stopping time `τ`, the process `1_{τ > ⊥} X^τ` is a local
martingale. No usual conditions are needed. -/
protected theorem stopIndicator (hX : IsLocalMartingale X ℱ P) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime ℱ τ) : IsLocalMartingale (stopIndicator τ X) ℱ P :=
  isLocalMartingale_iff.2 <| isStable_iff_stopIndicator.1
    ℱ.isStable_martingale_isCadlag.locally X (isLocalMartingale_iff.1 hX) τ hτ

end ProbabilityTheory.IsLocalMartingale

namespace MeasureTheory.IsStronglyProgressive

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section LinearOrder

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- Indicator-stopping preserves local martingality for a strongly progressive process with
almost-surely right-continuous paths. The stopping time may be infinite or have arbitrary range;
no usual-filtration conditions are imposed. -/
theorem locally_martingale_stopIndicator (hp : IsStronglyProgressive ℱ X)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (stopIndicator τ X) P := by
  have hreg := (hp.locally_iff_locally_isStronglyProgressive_ae_isRightContinuous hc _).1 hM
  exact (isStable_iff_stopIndicator.mp
    (ℱ.isStable_martingale_isStronglyProgressive_ae_isRightContinuous
      (P := P) (E := E)).locally X hreg τ hτ).left

/-- Stopping preserves local martingality for a strongly progressive process with almost-surely
right-continuous paths, without an indicator at the stopping time. Native localizing stages
still include their own initial-time indicators; no initial moment is required. -/
theorem locally_martingale_stoppedProcess (hp : IsStronglyProgressive ℱ X)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (MeasureTheory.stoppedProcess X τ) P := by
  have hreg := (hp.locally_iff_locally_isStronglyProgressive_ae_isRightContinuous hc _).1 hM
  refine ⟨hreg.localSeq, hreg.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hn := hreg.stoppedProcess_localSeq n
  rw [stoppedProcess_indicator_comm', stoppedProcess_stoppedProcess, inf_comm,
    ← stoppedProcess_stoppedProcess, ← stoppedProcess_indicator_comm',
    ← stoppedProcess_indicator_comm']
  exact hn.1.stoppedProcess hn.2.1 hn.2.2 hτ

end LinearOrder

section ConditionallyComplete

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- On a right-continuous filtration, a pre-localizing sequence of martingale stages suffices
for a strongly progressive process with almost-surely right-continuous paths to be local. -/
theorem locally_martingale_of_isPreLocalizingSequence [ℱ.IsRightContinuous]
    (hp : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {τ : ℕ → Ω → WithTop ι} (hτ : IsPreLocalizingSequence ℱ τ P)
    (hM : ∀ n, Martingale (stopIndicator (τ n) X) ℱ P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P := by
  refine ((ℱ.isStable_martingale_isStronglyProgressive_ae_isRightContinuous
    (P := P) (E := E)).locally_of_isPreLocalizingSequence' hτ (fun n ↦ ?_)).left
  rw [← stopIndicator_def]
  exact ⟨hM n, isStable_iff_stopIndicator.mp
    (ℱ.isStable_isStronglyProgressive.and (ℱ.isStable_ae_isRightContinuous P))
    X ⟨hp, hc⟩ (τ n) (hτ.isStoppingTime n)⟩

/-- On a right-continuous filtration, iterated native local martingality is equivalent to
native local martingality for a strongly progressive process with almost-surely right-continuous
paths. Neither completeness nor integrability of the initial value is assumed. -/
@[simp]
theorem locally_locally_martingale_iff [ℱ.IsRightContinuous]
    (hp : IsStronglyProgressive ℱ X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    Locally (fun Y ↦ Locally (fun Z ↦ Martingale Z ℱ P) ℱ Y P) ℱ X P ↔
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P := by
  constructor
  · intro hM
    have hreg := (hp.locally_iff_locally_isStronglyProgressive_ae_isRightContinuous hc _).1 hM
    have hstable := ℱ.isStable_martingale_isStronglyProgressive_ae_isRightContinuous
      (P := P) (E := E)
    refine (hstable.locally_induction' ?_ hreg).left
    exact fun _ ⟨hY, hpY, hcY⟩ ↦
      (hpY.locally_iff_locally_isStronglyProgressive_ae_isRightContinuous hcY _).1 hY
  · exact fun hM ↦ Locally.of_prop hM

end ConditionallyComplete

end MeasureTheory.IsStronglyProgressive
