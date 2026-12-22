/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.Debut

/-!
# Hitting times of progressive processes

The first entrance time of a process into a set `s` after a time `a` is the debut of the set
`{(t, ω) | a ≤ t ∧ X t ω ∈ s}` of time × sample space
(`MeasureTheory.hittingAfter_eq_debut`). When the process is progressive and `s` is measurable,
this set is progressive, so the debut theorem applies: for a right-continuous filtration with
complete trims of an s-finite measure, the first entrance time is a stopping time. In particular
the first times at which a real process reaches or exceeds a level, `MeasureTheory.leastGE` and
`MeasureTheory.leastGT`, are stopping times.

Time is any standard Borel conditionally complete linear order with a bottom element and a
first-countable order topology. It may be discrete, continuous or have a last time. No regularity
of the paths is needed, and the target is an arbitrary measurable set, neither open nor closed.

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

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-- The first entrance time of a process into `s` after time `a` is the debut of the set of
points `(t, ω)` with `a ≤ t` and `X t ω ∈ s`. -/
theorem hittingAfter_eq_debut (X : ι → Ω → E) (s : Set E) (a : ι) :
    (fun ω ↦ Function.hittingAfter (X · ω) s a) =
      TauCeti.debut {p : ι × Ω | a ≤ p.1 ∧ X p.1 p.2 ∈ s} := by
  funext ω
  refine le_antisymm ?_ (Function.le_hittingAfter fun t hat hts ↦
    TauCeti.debut_le_of_mem (s := {p : ι × Ω | a ≤ p.1 ∧ X p.1 p.2 ∈ s}) ⟨hat, hts⟩)
  exact TauCeti.le_debut_iff.2 fun t ht ↦ Function.hittingAfter_le_of_mem ht.1 ht.2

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

variable [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]

/-- For a right-continuous filtration with complete trims of an s-finite measure, the first
entrance time after `a` of a strongly progressive process into a measurable set is a stopping
time. -/
theorem isStoppingTime_hittingAfter (hX : IsStronglyProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    {s : Set E} (hs : MeasurableSet s) (a : ι) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (X · ω) s a) :=
  hX.isProgressive.isStoppingTime_hittingAfter P hs a

/-- For a right-continuous filtration with complete trims of an s-finite measure, the first time
at which a strongly progressive process is at least `r` is a stopping time. -/
theorem isStoppingTime_leastGE [Preorder E] [ClosedIciTopology E]
    (hX : IsStronglyProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (r : E) : IsStoppingTime ℱ (leastGE X r) :=
  hX.isStoppingTime_hittingAfter P measurableSet_Ici ⊥

/-- For a right-continuous filtration with complete trims of an s-finite measure, the first time
at which a strongly progressive process is greater than `r` is a stopping time. -/
theorem isStoppingTime_leastGT [LinearOrder E] [ClosedIicTopology E]
    (hX : IsStronglyProgressive ℱ X)
    (P : Measure Ω) [SFinite P] [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete]
    (r : E) : IsStoppingTime ℱ (leastGT X r) :=
  hX.isStoppingTime_hittingAfter P measurableSet_Ioi ⊥

end IsStronglyProgressive

end MeasureTheory
