/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.Period

/-!
# Primitive transition matrices

A nonnegative square matrix is *primitive* (Mathlib's `Matrix.IsPrimitive`) when some positive
power of it has all entries positive. For a finite kernel `κ` on a finite state space, the powers
of the real transition matrix `P x y = κ x {y}` are the transition matrices of the powers of `κ`,
so `P` is primitive exactly when, for some `k > 0`, every state reaches every state with positive
probability in exactly `k` steps.

This file shows that this happens exactly when the chain is irreducible and aperiodic, by
transferring the matrix criterion `Matrix.isPrimitive_iff_period_eq_one` (primitive iff irreducible
of period one) along two bridges: the transition matrix is irreducible exactly when every state
reaches every state in a positive number of steps, and the period of a state for the transition
matrix is its period for the kernel.

Primitivity is the hypothesis of the Perron–Frobenius theorem for primitive matrices, which makes
`1` the only eigenvalue of modulus `1` of the transition matrix of an irreducible aperiodic chain.

## Main statements

* `ProbabilityTheory.Kernel.isPrimitive_transitionMatrix_iff_exists_pos_pow`: the transition
  matrix is primitive exactly when some positive power of the kernel charges every state from
  every state.
* `ProbabilityTheory.Kernel.isIrreducible_transitionMatrix_iff`: the transition matrix is
  irreducible exactly when every state reaches every state in a positive number of steps.
* `ProbabilityTheory.Kernel.period_transitionMatrix`: the periods of the transition matrix are
  those of the kernel.
* `ProbabilityTheory.Kernel.IsAperiodic.isPrimitive_transitionMatrix`: the transition matrix of an
  irreducible aperiodic kernel is primitive.
* `ProbabilityTheory.Kernel.isPrimitive_transitionMatrix_iff`: the transition matrix is primitive
  exactly when the kernel is irreducible and aperiodic.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 1.7.
-/

public section

open MeasureTheory Filter

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {κ : Kernel S S} [IsFiniteKernel κ]

/-- An entry of a power of the transition matrix of a finite kernel is positive exactly when the
corresponding power of the kernel charges the target state. -/
theorem transitionMatrix_pow_apply_pos_iff (k : ℕ) (x y : S) :
    0 < (κ.transitionMatrix ^ k) x y ↔ 0 < (κ ^ k) x {y} := by
  simp only [← transitionMatrix_pow, transitionMatrix_apply, measureReal_def,
    ENNReal.toReal_pos_iff, measure_lt_top, and_true]

/-- The transition matrix of a finite kernel is primitive exactly when, for some `k > 0`, the
`k`-step kernel charges every state from every state: `0 < (κ ^ k) x {y}` for all `x` and `y`. -/
theorem isPrimitive_transitionMatrix_iff_exists_pos_pow :
    κ.transitionMatrix.IsPrimitive ↔ ∃ k > 0, ∀ x y, 0 < (κ ^ k) x {y} := by
  rw [Matrix.isPrimitive_iff, and_iff_right (transitionMatrix_nonneg κ)]
  simp only [transitionMatrix_pow_apply_pos_iff]

omit [Fintype S] [DecidableEq S] in
/-- The transition matrix of a finite kernel is irreducible exactly when, for all `x` and `y`,
some `k > 0` has `0 < (κ ^ k) x {y}`. -/
theorem isIrreducible_transitionMatrix_iff [Finite S] :
    κ.transitionMatrix.IsIrreducible ↔ ∀ x y, ∃ k > 0, 0 < (κ ^ k) x {y} := by
  cases nonempty_fintype S
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrix_nonneg κ)]
  simp only [transitionMatrix_pow_apply_pos_iff]

/-- The period of a state for the transition matrix of a finite kernel is its period for the
kernel. -/
theorem period_transitionMatrix (x : S) : κ.transitionMatrix.period x = κ.period x := by
  rw [Matrix.period_def, period_def]
  congr 1
  ext n
  simp only [Matrix.mem_returnLengths, mem_returnLengths, transitionMatrix_pow_apply_pos_iff]

/-- **Primitivity criterion.** The transition matrix of a finite kernel on a finite state space is
primitive exactly when the kernel is irreducible and aperiodic. This is the kernel form of
`Matrix.isPrimitive_iff_period_eq_one`. -/
theorem isPrimitive_transitionMatrix_iff :
    κ.transitionMatrix.IsPrimitive ↔ IsIrreducible Measure.count κ ∧ κ.IsAperiodic := by
  obtain hS | ⟨⟨x⟩⟩ := isEmpty_or_nonempty S
  · exact iff_of_true (isPrimitive_transitionMatrix_iff_exists_pos_pow.2 ⟨1, one_pos, isEmptyElim⟩)
      ⟨isIrreducible_count_iff_forall_reaches.2 isEmptyElim, isAperiodic_iff.2 isEmptyElim⟩
  rw [Matrix.isPrimitive_iff_period_eq_one x, isIrreducible_transitionMatrix_iff,
    period_transitionMatrix]
  refine ⟨fun ⟨h, hx⟩ ↦ ?_, fun ⟨_, hκ⟩ ↦ ⟨fun x y ↦ ?_, isAperiodic_iff.1 hκ x⟩⟩
  · have : IsIrreducible Measure.count κ := isIrreducible_count_iff_forall_reaches.2
      fun x y ↦ (reaches_def x y).2 ((h x y).imp fun _ ↦ And.right)
    exact ⟨this, (isAperiodic_iff_period_eq_one x).2 hx⟩
  · obtain ⟨k, hk, hk0⟩ :=
      ((hκ.eventually_pos_pow_apply_singleton x y).and (eventually_gt_atTop 0)).exists
    exact ⟨k, hk0, hk⟩

/-- **An irreducible aperiodic chain has a primitive transition matrix.** -/
theorem IsAperiodic.isPrimitive_transitionMatrix [IsIrreducible Measure.count κ]
    (hκ : κ.IsAperiodic) : κ.transitionMatrix.IsPrimitive :=
  isPrimitive_transitionMatrix_iff.2 ⟨‹_›, hκ⟩

end ProbabilityTheory.Kernel
