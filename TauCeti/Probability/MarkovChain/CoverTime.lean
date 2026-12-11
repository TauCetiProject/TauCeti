/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Order.Lattice
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic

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
open scoped ENNReal

namespace Finset

variable {S : Type*}

/-- The time by which the path `ω` has visited every state in `A`, counting time zero.
It is zero for the empty set and infinite if any state of `A` is never visited. -/
noncomputable def coverTime (A : Finset S) (ω : ℕ → S) : WithTop ℕ :=
  A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω

/-- The `coverTime` is the finite supremum of singleton hitting times. -/
theorem coverTime_eq_sup (A : Finset S) (ω : ℕ → S) :
    coverTime A ω = A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω :=
  (rfl)

/-- The `coverTime` of the empty set is zero along every path. -/
@[simp] theorem coverTime_empty (ω : ℕ → S) : coverTime ∅ ω = 0 := by
  rw [coverTime_eq_sup, Finset.sup_empty, bot_eq_zero]

/-- Covering a singleton takes exactly the first hitting time of its state. -/
@[simp] theorem coverTime_singleton (y : S) (ω : ℕ → S) :
    coverTime {y} ω = hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω := by
  rw [coverTime_eq_sup, Finset.sup_singleton]

/-- Covering an enlarged target takes the maximum of the old cover time and the
first hitting time of the inserted state. -/
@[simp] theorem coverTime_insert [DecidableEq S] (A : Finset S) (y : S) (ω : ℕ → S) :
    coverTime (insert y A) ω =
      max (hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω) (coverTime A ω) := by
  simp only [coverTime_eq_sup, Finset.sup_insert]

/-- A path covers the target by a given time exactly when it hits each target state by then. -/
@[simp] theorem coverTime_le_iff {A : Finset S} {ω : ℕ → S} {t : WithTop ℕ} :
    coverTime A ω ≤ t ↔
      ∀ y ∈ A, hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω ≤ t := by
  rw [coverTime_eq_sup, Finset.sup_le_iff]

/-- The cover time is infinite exactly when the path never visits some target state. -/
@[simp] theorem coverTime_eq_top_iff {A : Finset S} {ω : ℕ → S} :
    coverTime A ω = ⊤ ↔ ∃ y ∈ A, ∀ n, ω n ≠ y := by
  rw [coverTime_eq_sup, Finset.sup_eq_top_iff]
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
  rw [funext (coverTime_eq_sup A)]
  exact A.measurable_sup_apply fun y hy => measurable_hittingAfter_coord (hA y hy) 0

/-- Enlarging the target set cannot decrease the `coverTime` along a fixed path. -/
theorem coverTime_mono {A B : Finset S} (hAB : A ⊆ B) (ω : ℕ → S) :
    coverTime A ω ≤ coverTime B ω := by
  rw [coverTime_eq_sup, coverTime_eq_sup]
  exact Finset.sup_mono hAB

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
theorem meanCoverTime_def (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) :
    κ.meanCoverTime ν A = ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂markovChainLaw ν κ :=
  (rfl)

/-- The `meanCoverTime` of the empty set is zero for every initial law and Markov kernel. -/
@[simp] theorem meanCoverTime_empty : κ.meanCoverTime ν ∅ = 0 := by
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  simp only [meanCoverTime_def, coverTime_empty, hzero, lintegral_zero]

/-- The `meanCoverTime` of a singleton equals the `meanHittingTime` of that state. -/
@[simp] theorem meanCoverTime_singleton (y : S) :
    κ.meanCoverTime ν {y} = κ.meanHittingTime ν {y} := by
  simp only [meanCoverTime_def, coverTime_singleton, meanHittingTime_def]

/-- Enlarging the target set cannot decrease the mean cover time. -/
theorem meanCoverTime_mono {A B : Finset S} (hAB : A ⊆ B) :
    κ.meanCoverTime ν A ≤ κ.meanCoverTime ν B := by
  simp only [meanCoverTime_def]
  exact lintegral_mono fun ω => ENat.toENNReal_mono (coverTime_mono hAB ω)

/-- The mean time to hit a target state is bounded by the mean time to cover the target. -/
theorem meanHittingTime_le_meanCoverTime {A : Finset S} {y : S} (hy : y ∈ A) :
    κ.meanHittingTime ν {y} ≤ κ.meanCoverTime ν A := by
  rw [meanHittingTime_def, meanCoverTime_def]
  exact lintegral_mono fun ω => ENat.toENNReal_mono (hittingAfter_le_coverTime hy ω)

end ProbabilityTheory.Kernel
