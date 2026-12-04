/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.MarkovChain

/-!
# Cover times of a Markov chain

The `coverTime` of a finite set along a path is the supremum of its singleton
`hittingAfter` times, counting time zero. The `meanCoverTime` is its extended
nonnegative expectation under `TauCeti.Probability.markovChainLaw`.

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §11.1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.MarkovChain

variable {S : Type*}

/-- The time by which the path `ω` has visited every state in `A`, counting time zero.
It is zero for the empty set and infinite if any state of `A` is never visited. -/
noncomputable def coverTime (A : Finset S) (ω : ℕ → S) : WithTop ℕ :=
  A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω

/-- The `coverTime` is the finite supremum of singleton hitting times. -/
@[simp] theorem coverTime_def (A : Finset S) (ω : ℕ → S) :
    coverTime A ω = A.sup fun y => hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω := by
  rw [coverTime]

/-- The `coverTime` of the empty set is zero along every path. -/
theorem coverTime_empty (ω : ℕ → S) : coverTime ∅ ω = 0 := by
  rw [coverTime, Finset.sup_empty]
  exact bot_eq_zero

/-- Enlarging the target set cannot decrease the `coverTime` along a fixed path. -/
theorem coverTime_mono {A B : Finset S} (hAB : A ⊆ B) (ω : ℕ → S) :
    coverTime A ω ≤ coverTime B ω := by
  rw [coverTime, coverTime]
  exact Finset.sup_mono hAB

/-- Every state `y ∈ A` is first hit no later than the `coverTime` of `A`. -/
theorem hittingAfter_le_coverTime {A : Finset S} {y : S} (hy : y ∈ A) (ω : ℕ → S) :
    hittingAfter (fun n (w : ℕ → S) => w n) {y} 0 ω ≤ coverTime A ω := by
  rw [coverTime]
  exact Finset.le_sup (f := fun z => hittingAfter (fun n (w : ℕ → S) => w n) {z} 0 ω) hy

/-- The expected `coverTime` of `A` for the chain with transition kernel `κ`
and initial law `ν`, allowing an infinite expectation. -/
noncomputable def meanCoverTime [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂TauCeti.Probability.markovChainLaw ν κ

/-- `meanCoverTime` is the lower integral of the converted pathwise `coverTime`. -/
@[simp] theorem meanCoverTime_def [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) (A : Finset S) :
    meanCoverTime κ ν A =
      ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂TauCeti.Probability.markovChainLaw ν κ := by
  rw [meanCoverTime]

/-- The `meanCoverTime` of the empty set is zero for every initial law and Markov kernel. -/
theorem meanCoverTime_empty [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {ν : Measure S} : meanCoverTime κ ν ∅ = 0 := by
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  rw [meanCoverTime]
  simp only [coverTime_empty, hzero, lintegral_zero]

end ProbabilityTheory.MarkovChain
