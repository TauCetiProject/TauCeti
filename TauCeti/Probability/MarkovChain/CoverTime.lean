/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Order.Lattice
public import TauCeti.Probability.MarkovChain.MeanHittingTime

/-!
# Cover times of a Markov chain

The `Finset.coverTime` of a finite set along a path is the supremum of
its singleton `hittingAfter` times, counting time zero. The
`ProbabilityTheory.Kernel.meanCoverTime` is its extended nonnegative expectation
under `TauCeti.Probability.markovChainLaw`. In particular,
`ProbabilityTheory.Kernel.meanHittingTime_le_meanCoverTime` bounds the mean time to
hit a target state by the mean time to cover the target set.

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §11.1.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENat ENNReal

namespace Finset

variable {S : Type*}

/-- The time by which the path `ω` has visited every state in `A`, counting time zero.
It is zero for the empty set and infinite if any state of `A` is never visited. -/
noncomputable def coverTime (A : Finset S) (ω : ℕ → S) : ℕ∞ :=
  A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω

/-- The `coverTime` is the finite supremum of singleton hitting times. -/
theorem coverTime_eq_sup (A : Finset S) (ω : ℕ → S) :
    coverTime A ω = A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω :=
  (rfl)

/-- The `coverTime` of the empty set is zero along every path. -/
@[simp] theorem coverTime_empty (ω : ℕ → S) : coverTime ∅ ω = 0 := by
  exact Finset.sup_empty.trans bot_eq_zero

/-- Covering a singleton takes exactly the first hitting time of its state. -/
@[simp] theorem coverTime_singleton (y : S) (ω : ℕ → S) :
    coverTime {y} ω = hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω := by
  exact Finset.sup_singleton

/-- Covering an enlarged target takes the maximum of the old cover time and the
first hitting time of the inserted state. -/
theorem coverTime_insert [DecidableEq S] (A : Finset S) (y : S) (ω : ℕ → S) :
    coverTime (insert y A) ω =
      max (hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω) (coverTime A ω) := by
  exact Finset.sup_insert

/-- A path covers the target by a given time exactly when it hits each target state by then. -/
@[simp] theorem coverTime_le_iff {A : Finset S} {ω : ℕ → S} {t : ℕ∞} :
    coverTime A ω ≤ t ↔
      ∀ y ∈ A, hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω ≤ t := by
  exact Finset.sup_le_iff (α := WithTop ℕ)

/-- The cover time is infinite exactly when the path never visits some target state. -/
@[simp] theorem coverTime_eq_top_iff {A : Finset S} {ω : ℕ → S} :
    coverTime A ω = ⊤ ↔ ∃ y ∈ A, ∀ n, ω n ≠ y := by
  refine (Finset.sup_eq_top_iff (α := WithTop ℕ)).trans ?_
  simp only [hittingAfter_eq_top_iff, zero_le, true_implies, Set.mem_singleton_iff]

/-- The cover time is finite exactly when the path visits every target state. -/
@[simp] theorem coverTime_lt_top_iff {A : Finset S} {ω : ℕ → S} :
    coverTime A ω < ⊤ ↔ ∀ y ∈ A, ∃ n, ω n = y := by
  rw [lt_top_iff_ne_top, ne_eq, coverTime_eq_top_iff]
  push Not
  rfl

/-- The cover time is measurable if each singleton in the target is measurable. -/
theorem measurable_coverTime [MeasurableSpace S] {A : Finset S}
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) : Measurable (coverTime A) := by
  have hs : Measurable fun ω : ℕ → S =>
      A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω :=
    A.measurable_sup_apply fun y hy => measurable_hittingAfter_coord (hA y hy) 0
  exact (measurable_of_countable (β := ℕ∞) fun t : WithTop ℕ => t).comp hs

/-- Enlarging the target set cannot decrease the `coverTime` along a fixed path. -/
theorem coverTime_mono {A B : Finset S} (hAB : A ⊆ B) (ω : ℕ → S) :
    coverTime A ω ≤ coverTime B ω := by
  exact Finset.sup_mono (α := WithTop ℕ) hAB

/-- Every state `y ∈ A` is first hit no later than the `coverTime` of `A`. -/
theorem hittingAfter_le_coverTime {A : Finset S} {y : S} (hy : y ∈ A) (ω : ℕ → S) :
    hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω ≤ coverTime A ω :=
  coverTime_le_iff.mp le_rfl y hy

end Finset

namespace ProbabilityTheory.Kernel

open Finset

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
  {ν : Measure S}

/-- The expected `coverTime` of `A` for the chain with transition kernel `κ`
and initial law `ν`, allowing an infinite expectation. -/
noncomputable def meanCoverTime (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂markovChainLaw ν κ

/-- `meanCoverTime` is the lower integral of the converted pathwise `coverTime`. -/
theorem meanCoverTime_eq_lintegral (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) :
    κ.meanCoverTime ν A = ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂markovChainLaw ν κ :=
  (rfl)

/-- The `meanCoverTime` of the empty set is zero for every initial law and Markov kernel. -/
@[simp] theorem meanCoverTime_empty : κ.meanCoverTime ν ∅ = 0 := by
  rw [meanCoverTime_eq_lintegral]
  simp only [coverTime_empty, ENat.toENNReal_zero, lintegral_zero]

/-- Enlarging the target set cannot decrease the mean cover time. -/
theorem meanCoverTime_mono {A B : Finset S} (hAB : A ⊆ B) :
    κ.meanCoverTime ν A ≤ κ.meanCoverTime ν B := by
  rw [meanCoverTime_eq_lintegral, meanCoverTime_eq_lintegral]
  exact lintegral_mono fun ω => ENat.toENNReal_mono (coverTime_mono hAB ω)

/-- The mean time to hit a target state is bounded by the mean time to cover the target. -/
theorem meanHittingTime_le_meanCoverTime {A : Finset S} {y : S} (hy : y ∈ A) :
    κ.meanHittingTime ν {y} ≤ κ.meanCoverTime ν A := by
  rw [meanHittingTime_def, meanCoverTime_eq_lintegral]
  exact lintegral_mono fun ω => ENat.toENNReal_mono (hittingAfter_le_coverTime hy ω)

end ProbabilityTheory.Kernel
