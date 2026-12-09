/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.NullAugmentation
public import Mathlib.Probability.Process.Adapted

/-!
# Null augmentation without completing the ambient space

`MeasureTheory.Filtration.ambientNullAugmentation` adjoins the ambient-measurable null
sets to a filtration, while retaining the original ambient measurable space and measure.
An event belongs to the augmented filtration exactly when it is ambient-measurable and
agrees almost everywhere with an event of the original filtration. This is the least
filtration containing the original information and all ambient-measurable null events.

Unlike `Filtration.nullAugment`, this construction does not adjoin nonmeasurable subsets
of null sets. Completing its sigma-algebras afterwards recovers `Filtration.nullAugment`.
Equivalent measures give the same augmentation. Ambient-measurable versions of adapted
processes become adapted after this augmentation; no path regularity is needed for that
fixed-time assertion. On a first-countable linearly ordered time axis with the order topology,
original-space null augmentation commutes with right-continuation
(`MeasureTheory.Filtration.rightCont_ambientNullAugmentation`).

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.7.A.
-/

public section

open Filter MeasurableSpace
open scoped symmDiff

namespace MeasureTheory.Filtration

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]

/-- Adjoin every ambient-measurable null event at every time, without changing the
ambient measurable space. This is the closure operator on filtrations whose closed elements
are the filtrations already containing every ambient-measurable `P`-null event
(`MeasureTheory.Filtration.isClosed_ambientNullAugmentation_iff`), so inflation, minimality,
monotonicity and idempotence are `ClosureOperator.le_closure`,
`ClosureOperator.IsClosed.closure_le_iff`, `ClosureOperator.monotone` and
`ClosureOperator.idempotent`. -/
noncomputable def ambientNullAugmentation (P : Measure Ω) : ClosureOperator (Filtration ι m) :=
  .ofPred
    (fun ℱ ↦
      { seq i := m ⊓ ℱ.nullAugment P i
        mono' _ _ hij := inf_le_inf_left m ((ℱ.nullAugment P).mono hij)
        le' _ := inf_le_left })
    (fun 𝒢 ↦ ∀ i (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[𝒢 i] s)
    (fun ℱ i ↦ le_inf (ℱ.le i) (ℱ.le_nullAugment P i))
    (fun ℱ i _ hs hP ↦ measurableSet_inf.mpr ⟨hs, ℱ.measurableSet_nullAugment_of_null P i hP⟩)
    (fun ℱ 𝒢 h h𝒢 i s hs ↦ by
      obtain ⟨hs, t, ht, hst⟩ := measurableSet_inf.mp hs |>.imp_right
        (ℱ.measurableSet_nullAugment_iff P i s).mp
      have hdiff := h𝒢 i (s ∆ t) (hs.symmDiff (ℱ.le i t ht))
        (measure_symmDiff_eq_zero_iff.mpr hst)
      simpa using hdiff.symmDiff (h i t ht))

/-- The original-space augmentation is the ambient-measurable part of the completed
augmentation. -/
@[simp]
theorem ambientNullAugmentation_apply (P : Measure Ω) (ℱ : Filtration ι m) (i : ι) :
    ambientNullAugmentation P ℱ i = m ⊓ ℱ.nullAugment P i :=
  (rfl)

/-- The filtrations fixed by `ambientNullAugmentation P` are those already containing every
ambient-measurable `P`-null event. -/
theorem isClosed_ambientNullAugmentation_iff (P : Measure Ω) (𝒢 : Filtration ι m) :
    (ambientNullAugmentation P).IsClosed 𝒢 ↔
      ∀ i (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[𝒢 i] s :=
  Iff.rfl

/-- Augmented events are precisely the ambient-measurable events having an original
filtration-measurable representative modulo null sets. -/
theorem measurableSet_ambientNullAugmentation_iff (P : Measure Ω) (ℱ : Filtration ι m)
    (i : ι) (s : Set Ω) :
    MeasurableSet[ambientNullAugmentation P ℱ i] s ↔
      MeasurableSet s ∧ ∃ t, MeasurableSet[ℱ i] t ∧ s =ᵐ[P] t := by
  rw [ambientNullAugmentation_apply, measurableSet_inf, measurableSet_nullAugment_iff]

/-- All ambient-measurable null events are known at every time. -/
theorem measurableSet_ambientNullAugmentation_of_null (P : Measure Ω) (ℱ : Filtration ι m)
    (i : ι) {s : Set Ω} (hs : MeasurableSet s) (hP : P s = 0) :
    MeasurableSet[ambientNullAugmentation P ℱ i] s :=
  (isClosed_ambientNullAugmentation_iff P _).mp ((ambientNullAugmentation P).isClosed_closure ℱ)
    i s hs hP

/-- The augmentation is closed under ambient-measurable changes on null sets. -/
theorem measurableSet_ambientNullAugmentation_congr (P : Measure Ω) (ℱ : Filtration ι m)
    (i : ι) {s t : Set Ω} (hs : MeasurableSet s)
    (ht : MeasurableSet[ambientNullAugmentation P ℱ i] t) (hst : s =ᵐ[P] t) :
    MeasurableSet[ambientNullAugmentation P ℱ i] s := by
  obtain ⟨_, u, hu, htu⟩ := (measurableSet_ambientNullAugmentation_iff P ℱ i t).mp ht
  exact (measurableSet_ambientNullAugmentation_iff P ℱ i s).mpr ⟨hs, u, hu, hst.trans htu⟩

/-- If the only ambient-measurable null event is empty, every filtration is unchanged.
This applies, for example, to a finite discrete space charging every point. -/
theorem ambientNullAugmentation_eq_self_of_forall_measure_eq_zero_eq_empty
    (P : Measure Ω) (ℱ : Filtration ι m)
    (hP : ∀ s : Set Ω, MeasurableSet s → P s = 0 → s = ∅) :
    ambientNullAugmentation P ℱ = ℱ :=
  ((isClosed_ambientNullAugmentation_iff P ℱ).mpr fun i s hs hnull ↦
    (hP s hs hnull).symm ▸ @MeasurableSet.empty Ω (ℱ i)).closure_eq

/-- Equivalent measures give the same original-space augmentation. -/
theorem ambientNullAugmentation_eq_of_absolutelyContinuous {P Q : Measure Ω}
    (ℱ : Filtration ι m) (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    ambientNullAugmentation P ℱ = ambientNullAugmentation Q ℱ := by
  apply Filtration.ext
  funext i
  simp only [ambientNullAugmentation_apply,
    ℱ.nullAugment_apply_eq_of_absolutelyContinuous hPQ hQP]

/-- Completing after original-space null augmentation gives the same completed filtration
as completing directly. Equality is stated at each time to keep the ambient spaces explicit.
Use this lemma by rewriting: simplification expands the filtration evaluations first. -/
theorem nullAugment_ambientNullAugmentation_apply (P : Measure Ω) (ℱ : Filtration ι m) (i : ι) :
    (ambientNullAugmentation P ℱ).nullAugment P i = ℱ.nullAugment P i := by
  apply le_antisymm
  · intro s hs
    obtain ⟨t, ht, hst⟩ :=
      ((ambientNullAugmentation P ℱ).measurableSet_nullAugment_iff P i s).mp hs
    obtain ⟨_, u, hu, htu⟩ := (measurableSet_ambientNullAugmentation_iff P ℱ i t).mp ht
    exact (ℱ.measurableSet_nullAugment_iff P i s).mpr ⟨u, hu, hst.trans htu⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := (ℱ.measurableSet_nullAugment_iff P i s).mp hs
    exact ((ambientNullAugmentation P ℱ).measurableSet_nullAugment_iff P i s).mpr
      ⟨t, (ambientNullAugmentation P).le_closure ℱ i t ht, hst⟩

end MeasureTheory.Filtration

namespace MeasureTheory.Filtration

/-- At every time of a partially ordered index set, the right-continuation of the original-space
null augmentation is the ambient-measurable part of `(ℱ.nullAugment P).rightCont`. -/
theorem rightCont_ambientNullAugmentation_apply_eq_inf {Ω ι : Type*} {m : MeasurableSpace Ω}
    [PartialOrder ι] (ℱ : Filtration ι m) (P : Measure Ω) (i : ι) :
    (ambientNullAugmentation P ℱ).rightCont i = m ⊓ (ℱ.nullAugment P).rightCont i := by
  classical
  let := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  by_cases hne : (nhdsWithin i (Set.Ioi i)).NeBot
  · rw [(ambientNullAugmentation P ℱ).rightCont_eq_of_neBot_nhdsGT i,
      (ℱ.nullAugment P).rightCont_eq_of_neBot_nhdsGT i]
    refine le_antisymm ?_ ?_
    · obtain ⟨j₀, hj₀⟩ := hne.nonempty_of_mem self_mem_nhdsWithin
      exact le_inf ((iInf₂_le j₀ hj₀).trans inf_le_left)
        (le_iInf₂ fun j hj ↦ (iInf₂_le j hj).trans inf_le_right)
    · exact le_iInf₂ fun j hj ↦ inf_le_inf_left m (iInf₂_le j hj)
  · rw [rightCont_apply, ite_eq_right hne, rightCont_apply, ite_eq_right hne,
      ambientNullAugmentation_apply]

/-- On a first-countable linearly ordered time axis with the order topology, original-space null
augmentation commutes with right-continuation (via
`MeasureTheory.Filtration.rightCont_nullAugment_apply`). Neither density nor absence of a maximum
time is required. -/
theorem rightCont_ambientNullAugmentation {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    (ℱ : Filtration ι m) (P : Measure Ω) :
    (ambientNullAugmentation P ℱ).rightCont = ambientNullAugmentation P ℱ.rightCont := by
  apply Filtration.ext
  funext i
  rw [rightCont_ambientNullAugmentation_apply_eq_inf, rightCont_nullAugment_apply,
    ambientNullAugmentation_apply]

/-- Original-space null augmentation preserves right-continuity of filtrations on any
first-countable linearly ordered time axis with the order topology. -/
instance isRightContinuous_ambientNullAugmentation {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    (ℱ : Filtration ι m) (P : Measure Ω) [ℱ.IsRightContinuous] :
    (ambientNullAugmentation P ℱ).IsRightContinuous :=
  ⟨by rw [rightCont_ambientNullAugmentation, IsRightContinuous.eq]⟩

/-- If every event of `ℱ.rightCont i` agrees `P`-almost everywhere with an event of `ℱ i`, then
`ℱ.rightCont` is contained in `ambientNullAugmentation P ℱ`. -/
theorem rightCont_le_ambientNullAugmentation_of_rightCont_le_nullAugment
    {Ω ι : Type*} {m : MeasurableSpace Ω} [PartialOrder ι]
    {ℱ : Filtration ι m} {P : Measure Ω} (h : ∀ i, ℱ.rightCont i ≤ ℱ.nullAugment P i) :
    ℱ.rightCont ≤ ambientNullAugmentation P ℱ :=
  fun i ↦ le_inf (ℱ.rightCont.le i) (h i)

/-- On a first-countable linearly ordered time axis with the order topology, if every event of
`ℱ.rightCont i` agrees `P`-almost everywhere with an event of `ℱ i`, then
`ambientNullAugmentation P ℱ` is right-continuous. -/
theorem isRightContinuous_ambientNullAugmentation_of_rightCont_le_nullAugment
    {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [FirstCountableTopology ι] {ℱ : Filtration ι m} {P : Measure Ω}
    (h : ∀ i, ℱ.rightCont i ≤ ℱ.nullAugment P i) :
    (ambientNullAugmentation P ℱ).IsRightContinuous := by
  constructor
  rw [rightCont_ambientNullAugmentation]
  exact ((ambientNullAugmentation P).monotone
    (rightCont_le_ambientNullAugmentation_of_rightCont_le_nullAugment h)).trans_eq
    ((ambientNullAugmentation P).idempotent ℱ)

end MeasureTheory.Filtration

namespace MeasureTheory.Adapted

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
  {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {ℱ : Filtration ι m} {P : Measure Ω} {X Y : (i : ι) → Ω → β i}

/-- An ambient-measurable version of an adapted process is adapted on the original-space
null augmentation. Equality is required only at each fixed time, not simultaneously. -/
theorem ambientNullAugmentation_of_ae_eq (hX : Adapted ℱ X)
    (hY : ∀ i, Measurable (Y i)) (hXY : ∀ i, X i =ᵐ[P] Y i) :
    Adapted (Filtration.ambientNullAugmentation P ℱ) Y := by
  intro i s hs
  exact (Filtration.measurableSet_ambientNullAugmentation_iff P ℱ i _).mpr
    ⟨hY i hs, X i ⁻¹' s, hX i hs, (hXY i).symm.preimage s⟩

end MeasureTheory.Adapted
