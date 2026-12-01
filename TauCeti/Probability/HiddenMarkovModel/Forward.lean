/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.OfFn

/-!
# The forward algorithm for hidden Markov models

`HMM.forward M y n s` sums the contributions at state `s` after reading observations
`y 0, …, y n`. The update propagates the previous weights through the transition law and
then multiplies by the emission density of the new state. Summing over the terminal state
gives the observation likelihood. With general emission densities this quantity is a density
relative to the observation reference measure and can exceed one.

For finite hidden state spaces, `HMM.likelihood_eq_matrix` evaluates the recursion by an ordered
product of transition and diagonal emission matrices, with a row vector for the initial weights.

## References

* L. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE **77** (1989), equations (18)–(21).
* R. van Handel, *Hidden Markov models*, Princeton lecture notes (2008), §3.1.
-/

public section

noncomputable section

open scoped ENNReal Matrix
open Matrix

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y) (y : ℕ → Y)

/-- Unnormalized forward weight of state `s` at time `n` given the observations through time `n`. -/
def forward : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0)
  | n + 1, s => (∑' r, forward n r * M.trans r s) * M.dens s (y (n + 1))

@[simp] theorem forward_zero (s : S) :
    M.forward y 0 s = M.init s * M.dens s (y 0) := by rfl

theorem forward_succ (n : ℕ) (s : S) :
    M.forward y (n + 1) s = (∑' r, M.forward y n r * M.trans r s) * M.dens s (y (n + 1)) := by
  rfl

/-- Observation likelihood at horizon `n`, summed over the state at time `n`. -/
def likelihood (n : ℕ) : ℝ≥0∞ := ∑' s, M.forward y n s

/-- The likelihood is the sum of the terminal forward weights. -/
theorem likelihood_eq_tsum_forward (n : ℕ) :
    M.likelihood y n = ∑' s, M.forward y n s := by rfl

/-- For finite state spaces, forward propagation is right multiplication of the initial row
vector by the chronological product of transition and diagonal emission matrices. -/
theorem forward_eq_vecMul [Fintype S] [DecidableEq S] (n : ℕ) :
    M.forward y n = (fun s ↦ M.init s * M.dens s (y 0)) ᵥ*
      (List.ofFn fun t : Fin n ↦
        Matrix.of (fun r s ↦ M.trans r s) *
          diagonal (fun s ↦ (M.dens s (y (t + 1)) : ℝ≥0∞))).prod := by
  induction n with
  | zero => funext s; simp [forward]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      ← vecMul_vecMul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih, ← vecMul_vecMul]
    funext s
    rw [vecMul_diagonal, forward_succ, tsum_fintype]
    rfl

/-- The finite-state observation likelihood is the row-matrix product for the forward weights
paired with the all-ones vector. -/
theorem likelihood_eq_matrix [Fintype S] [DecidableEq S] (n : ℕ) :
    M.likelihood y n = ((fun s ↦ M.init s * M.dens s (y 0)) ᵥ*
      (List.ofFn fun t : Fin n ↦
        Matrix.of (fun r s ↦ M.trans r s) *
          diagonal (fun s ↦ (M.dens s (y (t + 1)) : ℝ≥0∞))).prod)
      ⬝ᵥ 1 := by
  rw [← M.forward_eq_vecMul, dotProduct_one, likelihood, tsum_fintype]

end TauCeti.HMM
