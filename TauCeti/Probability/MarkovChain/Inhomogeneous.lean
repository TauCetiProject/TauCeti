/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Kernel.Composition.Inhomogeneous
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.ChainPath

/-!
# Dobrushin bounds for time-inhomogeneous chains

Products of time-dependent Markov kernels on a finite state space have nonincreasing
Dobrushin coefficients as the ending time increases. Splitting an interval bounds its
coefficient by the product of the coefficients of its two pieces. These estimates allow
contraction to be established on blocks of transitions rather than on individual steps.

The product from time zero also gives the existing `TauCeti.Probability.chainMarginal` law.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

open TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- The time-`n` marginal is obtained by applying the transition product to the initial law. -/
theorem chainMarginal_eq_inhomProd_comp (μ : Measure S) (P : ℕ → Kernel S S) (n : ℕ) :
    TauCeti.Probability.chainMarginal μ P n = inhomProd P 0 n ∘ₘ μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.Probability.chainMarginal_succ, ih, inhomProd_succ, Nat.zero_add,
      Measure.comp_assoc]

end MeasureTheory.Measure

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

variable [Finite S] [MeasurableSingletonClass S]
    (P : ℕ → Kernel S S) [∀ k, IsMarkovKernel (P k)]

/-- The coefficient of a whole interval is at most the product of the coefficients of two
consecutive subintervals. -/
theorem dobrushinCoeff_inhomProd_add_le (m n n' : ℕ) :
    (inhomProd P m (n + n')).dobrushinCoeff ≤
      (inhomProd P m n).dobrushinCoeff * (inhomProd P (m + n) n').dobrushinCoeff := by
  rw [inhomProd_add]
  exact Kernel.dobrushinCoeff_comp_le _ _

/-- Extending a transition interval cannot increase its Dobrushin coefficient. -/
theorem dobrushinCoeff_inhomProd_antitone (m : ℕ) :
    Antitone (fun n ↦ (inhomProd P m n).dobrushinCoeff) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (dobrushinCoeff_inhomProd_add_le P m n 1).trans
    (mul_le_of_le_one_right Kernel.tvBetweenStarts_nonneg Kernel.tvBetweenStarts_le_one)

end TauCeti
