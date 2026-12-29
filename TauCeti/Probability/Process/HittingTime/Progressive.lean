/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Hitting times of progressive processes

The first entrance time of a process into a set `s` after a time `a` is the infimum of the times
`t ≥ a` at which the process lies in `s`, and `⊤` if there are none. It is the debut of the set
`{(t, ω) | a ≤ t ∧ X t ω ∈ s}` of time × sample space
(`MeasureTheory.hittingAfter_eq_debut`). When the process is progressive and `s` is measurable,
this set is progressive, so the debut theorem applies: for a right-continuous filtration with
complete trims of an s-finite measure, the first entrance time is a stopping time. In particular
`MeasureTheory.leastGE` and `MeasureTheory.leastGT`, the infima of the times at which a process is
at least, respectively greater than, a level, are stopping times.

These infima need not be attained: at a finite first entrance time the process may lie outside the
target. Attainment needs further hypotheses, for instance a closed target and a right-continuous
path (`IsClosed.exists_hittingAfter_eq_of_isRightContinuous`).

Time is any standard Borel conditionally complete linear order with a bottom element and a
first-countable order topology. It may be discrete, continuous or have a last time. No regularity
of the paths is needed, and the target is an arbitrary measurable set, neither open nor closed.

Without a filtration, the first entrance time of a jointly measurable process into a measurable set
is almost everywhere measurable for every s-finite measure
(`MeasureTheory.aemeasurable_hittingAfter`). Here time need not have a bottom element: it is any
conditionally complete linear order with a second-countable order topology and its Borel σ-algebra.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland, 1978,
  Chapter IV, Theorem 50.

## Provenance

Hitting times of progressive processes are also treated in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file `BrownianMotion/Choquet/Debut.lean`
by Lorenzo Luccioli and Rémy Degenne. No code was copied; the statements and proofs here are
written from the mathematics.
-/

public section

open Set TopologicalSpace

namespace MeasureTheory

/-- The first entrance time after `a` of a jointly measurable process into a measurable set is
almost everywhere measurable for every s-finite measure. No filtration and no regularity of the
paths is needed. -/
theorem aemeasurable_hittingAfter {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι] {_ : MeasurableSpace Ω} [MeasurableSpace E] {X : ι → Ω → E}
    (hX : Measurable (Function.uncurry X)) {s : Set E} (hs : MeasurableSet s) (P : Measure Ω)
    [SFinite P] (a : ι) : AEMeasurable (fun ω ↦ Function.hittingAfter (X · ω) s a) P := by
  have := TauCeti.polishSpace_of_compactIccSpace ι
  refine (nullMeasurable_of_Iio fun b ↦ ?_).aemeasurable
  have hA : MeasurableSet {p : ι × Ω | (a ≤ p.1 ∧ (p.1 : WithTop ι) < b) ∧ X p.1 p.2 ∈ s} :=
    (measurable_fst (measurableSet_Ici.inter (WithTop.measurable_coe measurableSet_Iio))).inter
      (hX hs)
  convert hA.nullMeasurableSet_image_snd (μ := P) using 1
  ext ω
  simp [Function.hittingAfter_lt_iff_exists, and_assoc]

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-- The first entrance time of a process into `s` after time `a` is the debut of the set of
points `(t, ω)` with `a ≤ t` and `X t ω ∈ s`. -/
theorem hittingAfter_eq_debut (X : ι → Ω → E) (s : Set E) (a : ι) :
    (fun ω ↦ Function.hittingAfter (X · ω) s a) =
      TauCeti.debut {p : ι × Ω | a ≤ p.1 ∧ X p.1 p.2 ∈ s} := by
  funext ω
  simp only [hittingAfter_eq_iInf, TauCeti.debut_def, mem_ofPred_eq]

variable [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- **Hitting times of progressive processes are stopping times.** For a right-continuous
filtration with complete trims of an s-finite measure `P` (for instance when `ℱ.IsComplete P`),
the first entrance time after `a` of a progressive process into a measurable set is a stopping
time. -/
theorem IsProgressive.isStoppingTime_hittingAfter [MeasurableSpace E] (hX : IsProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    {s : Set E} (hs : MeasurableSet s) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) s a) := by
  have hmeas : MeasurableSet[ℱ.progressive] {p : ι × Ω | a ≤ p.1 ∧ X p.1 p.2 ∈ s} := by
    rw [ofPred_and]
    exact (ℱ.measurable_fst_progressive measurableSet_Ici).inter
      (hX.measurableSet_progressive_preimage hs)
  rw [hittingAfter_eq_debut]
  exact hmeas.isStoppingTime_debut P

namespace IsStronglyProgressive

variable [TopologicalSpace E] [PseudoMetrizableSpace E]

/-- For a right-continuous filtration with complete trims of an s-finite measure, the first
entrance time after `a` of a strongly progressive process into a measurable set is a stopping
time. -/
theorem isStoppingTime_hittingAfter [MeasurableSpace E] [BorelSpace E]
    (hX : IsStronglyProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    {s : Set E} (hs : MeasurableSet s) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) s a) :=
  hX.isProgressive.isStoppingTime_hittingAfter P hs a

/-- For a right-continuous filtration with complete trims of an s-finite measure, the infimum of
the times at which a strongly progressive process is at least `r` (`⊤` if there are none) is a
stopping time. The infimum need not be attained. -/
theorem isStoppingTime_leastGE [Preorder E] [ClosedIciTopology E]
    (hX : IsStronglyProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (r : E) : IsStoppingTime ℱ (leastGE X r) := by
  borelize E
  exact hX.isStoppingTime_hittingAfter P measurableSet_Ici ⊥

/-- For a right-continuous filtration with complete trims of an s-finite measure, the infimum of
the times at which a strongly progressive process is greater than `r` (`⊤` if there are none) is a
stopping time. The infimum need not be attained. -/
theorem isStoppingTime_leastGT [LinearOrder E] [ClosedIicTopology E]
    (hX : IsStronglyProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (r : E) : IsStoppingTime ℱ (leastGT X r) := by
  borelize E
  exact hX.isStoppingTime_hittingAfter P measurableSet_Ioi ⊥

end IsStronglyProgressive

end MeasureTheory
