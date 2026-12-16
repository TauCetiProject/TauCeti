/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.Period

/-!
# Primitive transition matrices

A nonnegative square matrix is *primitive* (Mathlib's `Matrix.IsPrimitive`) when some positive
power of it has all entries positive. For a finite kernel `κ` on a finite state space, the powers
of the real transition matrix `P x y = κ x {y}` are the transition matrices of the powers of `κ`,
so `P` is primitive exactly when, for some `k > 0`, every state reaches every state with positive
probability in exactly `k` steps.

This file shows that this happens exactly when the chain is irreducible and aperiodic. An
irreducible aperiodic chain reaches every state from every state at all sufficiently large times,
so a common time `k` exists. Conversely, a time `k > 0` at which every entry of `P ^ k` is positive
shows that every state reaches every state, and that every state returns to itself after both `k`
and `k + 1` steps, so its period divides `k` and `k + 1` and is therefore `1`.

Primitivity is the hypothesis of the Perron–Frobenius theorem for primitive matrices, which makes
`1` the only eigenvalue of modulus `1` of the transition matrix of an irreducible aperiodic chain.

## Main statements

* `ProbabilityTheory.Kernel.isPrimitive_transitionMatrix_iff_exists_pos_pow`: the transition
  matrix is primitive exactly when some positive power of the kernel charges every state from
  every state.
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

/-- The transition matrix of a finite kernel is primitive exactly when, for some `k > 0`, the
`k`-step kernel charges every state from every state: `0 < (κ ^ k) x {y}` for all `x` and `y`. -/
theorem isPrimitive_transitionMatrix_iff_exists_pos_pow :
    κ.transitionMatrix.IsPrimitive ↔ ∃ k > 0, ∀ x y, 0 < (κ ^ k) x {y} := by
  rw [Matrix.isPrimitive_iff, and_iff_right (transitionMatrix_nonneg κ)]
  simp only [← transitionMatrix_pow, transitionMatrix_apply, measureReal_def,
    ENNReal.toReal_pos_iff, measure_lt_top, and_true]

/-- **An irreducible aperiodic chain has a primitive transition matrix.** Every state reaches every
state with positive probability at all sufficiently large times, hence at a common time. -/
theorem IsAperiodic.isPrimitive_transitionMatrix [IsIrreducible Measure.count κ]
    (hκ : κ.IsAperiodic) : κ.transitionMatrix.IsPrimitive := by
  obtain ⟨k, hk, hk0⟩ := ((eventually_all.2 fun x ↦ eventually_all.2 fun y ↦
    hκ.eventually_pos_pow_apply_singleton x y).and (eventually_gt_atTop 0)).exists
  exact isPrimitive_transitionMatrix_iff_exists_pos_pow.2 ⟨k, hk0, hk⟩

/-- **Primitivity criterion.** The transition matrix of a finite kernel on a finite state space is
primitive exactly when the kernel is irreducible and aperiodic. -/
theorem isPrimitive_transitionMatrix_iff :
    κ.transitionMatrix.IsPrimitive ↔ IsIrreducible Measure.count κ ∧ κ.IsAperiodic := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hκ⟩ ↦ hκ.isPrimitive_transitionMatrix⟩
  obtain ⟨k, hk, hpos⟩ := isPrimitive_transitionMatrix_iff_exists_pos_pow.1 h
  refine ⟨isIrreducible_count_iff_forall_reaches.2 fun x y ↦
    (reaches_def x y).2 ⟨k, hpos x y⟩, isAperiodic_iff.2 fun x ↦ ?_⟩
  -- The chain leaves `x` in one step: the first step of a positive `k`-step mass charges some `z`.
  obtain ⟨z, hz⟩ : ∃ z, 0 < κ x {z} := by
    have hx := hpos x x
    rw [← Nat.add_sub_cancel' hk, pow_add_apply_eq_tsum, pos_iff_ne_zero,
      Ne, tsum_eq_zero_iff, not_forall] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, pos_iff_ne_zero.2 (by simpa using left_ne_zero_of_mul hz)⟩
  -- So `x` returns after `k` steps and after `1 + k` steps, and its period divides both.
  have hdvd : κ.period x ∣ k :=
    period_dvd_of_mem_returnLengths (mem_returnLengths.2 ⟨hk, hpos x x⟩)
  have hdvd' : κ.period x ∣ 1 + k := period_dvd_of_mem_returnLengths
    (mem_returnLengths.2 ⟨by lia, pow_add_apply_pos (by rwa [pow_one]) (hpos z x)⟩)
  exact Nat.dvd_one.1 ((Nat.dvd_add_left hdvd).1 hdvd')

end ProbabilityTheory.Kernel
