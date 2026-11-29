/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import TauCeti.LinearAlgebra.Matrix.Stochastic

/-!
# Maximal-coupling transition matrices on finite state spaces

Given two distributions `p` and `q` of total mass `1` on a finite state space `κ` taking values in
a linearly ordered field `R`, with `q` nonnegative, the maximal coupling keeps as much mass on the
diagonal as possible—`min (p a) (q a)` at each state `a`—and redistributes the excess
`max (p a - q a) 0` across states proportionally to their deficits `max (q c - p c) 0`. Dividing
each row by `p a` produces a row-stochastic transition matrix `M : κ → κ → R` pushing `p` forward
to `q` whose total off-diagonal mass `∑ a, p a * (1 - M a a)` equals the total variation distance
`(1 / 2) * ∑ a, |p a - q a|`. The matrix is the one of `Matrix.exists_mem_rowStochastic_vecMul_eq`.

## Main results

* `TauCeti.exists_transition_coupling`: existence of a maximal-coupling Markov transition matrix
  between any two finite probability distributions over a linearly ordered field.

## References

* T. Lindvall, *Lectures on the Coupling Method*, Wiley (1992), §I.2 (maximal coupling of discrete
  distributions).
-/

public section

open Finset

namespace TauCeti

variable {κ R : Type*} [Fintype κ] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Maximal-coupling transition kernel.** For `p q : κ → R` of total mass `1` on a finite type
`κ` with values in a linearly ordered field `R`, with `q` nonnegative, there is a Markov transition
matrix `M : κ → κ → R` pushing `p` forward to `q` whose diagonal mass at each `a` satisfies
`p a * M a a = min (p a) (q a)`, so that the total off-diagonal mass `∑ a, p a * (1 - M a a)`
equals the total variation distance `(1 / 2) * ∑ a, |p a - q a|`. -/
theorem exists_transition_coupling {p q : κ → R} (hp1 : ∑ c, p c = 1)
    (hq : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) :
    ∃ M : κ → κ → R,
      (∀ a c, 0 ≤ M a c) ∧
      (∀ a, ∑ c, M a c = 1) ∧
      (∀ c, ∑ a, p a * M a c = q c) ∧
      (∀ a, p a * M a a = min (p a) (q a)) ∧
      ∑ a, p a * (1 - M a a) = (1 / 2) * ∑ a, |p a - q a| := by
  classical
  obtain ⟨M, hM, hpM, hdiag⟩ :=
    Matrix.exists_mem_rowStochastic_vecMul_eq (hp1.trans hq1.symm) hq
  have hbal : ∑ a, (p a - q a) = 0 := by rw [sum_sub_distrib, hp1, hq1, sub_self]
  refine ⟨M, fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hM,
    Matrix.sum_row_of_mem_rowStochastic hM, fun c ↦ congrFun hpM c, fun a ↦ ?_, ?_⟩
  · -- The mass kept on the diagonal is `p a - max (p a - q a) 0 = min (p a) (q a)`.
    have h := hdiag a
    rcases le_total (p a) (q a) with hle | hle
    · rw [max_eq_right (sub_nonpos.2 hle)] at h
      rw [min_eq_left hle]
      linarith
    · rw [max_eq_left (sub_nonneg.2 hle)] at h
      rw [min_eq_right hle]
      linarith
  · have h := two_nsmul_sum_max_eq_sum_abs univ (fun a ↦ p a - q a) hbal
    rw [nsmul_eq_mul, Nat.cast_ofNat] at h
    simp_rw [hdiag]
    linarith

end TauCeti
