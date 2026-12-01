/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart

/-!
# Transporting one vector to another by a row-stochastic matrix

Given two vectors `p q : ι → R` on a finite index type over a linearly ordered field, with equal
total sum and `q i ≥ 0` wherever `q i < p i` (for instance, `q` nonnegative),
`Matrix.exists_mem_rowStochastic_vecMul_eq` gives a row-stochastic matrix `M` with `p ᵥ* M = q`
and `p i * (1 - M i i) = max (p i - q i) 0` at each index `i`.

Since the rows of this `M` sum to one, `p i * (1 - M i i)` is the mass it moves off the diagonal
from `i`, and it keeps the mass `p i * M i i = min (p i) (q i)` on the diagonal. For probability
distributions `p` and `q`, this `M` is the transition matrix of a maximal coupling: it keeps as
much mass on the diagonal as a coupling can, and its total off-diagonal mass
`∑ i, max (p i - q i) 0` is half the `ℓ¹` distance `∑ i, |p i - q i|`
(`Finset.two_nsmul_sum_max_eq_sum_abs`), the total variation distance.

The proof builds one such matrix, whose entries are not part of the statement: an index `i` with
`q i < p i` keeps the fraction `q i / p i` of its mass and sends the rest to the indices with a
deficit, in proportion to their deficits `max (q j - p j) 0`, and every other index keeps all of
its mass.

## Main results

* `Matrix.exists_mem_rowStochastic_vecMul_eq`: a row-stochastic matrix mapping `p` to `q` with
  exact off-diagonal mass `p i * (1 - M i i) = max (p i - q i) 0`.

## References

* T. Lindvall, *Lectures on the Coupling Method*, Wiley (1992), §I.2 (maximal coupling of discrete
  distributions).
-/

public section

namespace Matrix

open Finset

section TransitionMatrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- The transition matrix from `p` to `q`, as a diagonal matrix plus a rank-one matrix. An index
`i` with `q i < p i` keeps the fraction `q i / p i` of its mass and sends the fraction
`(p i - q i) / p i` to the indices `j` with a deficit, in proportion to their deficits
`max (q j - p j) 0`; every other index keeps all of its mass. -/
private def transitionMatrix (p q : ι → R) : Matrix ι ι R :=
  diagonal (fun i ↦ if q i < p i then q i / p i else 1) +
    vecMulVec (fun i ↦ if q i < p i then (p i - q i) / p i else 0)
      (fun j ↦ max (q j - p j) 0 / ∑ k, max (q k - p k) 0)

/-- If the total surplus of `p` over `q` equals the total deficit and `0 ≤ q i` wherever
`q i < p i`, then `transitionMatrix p q` is row-stochastic. -/
private theorem transitionMatrix_mem_rowStochastic {p q : ι → R}
    (hbal : ∑ i, max (p i - q i) 0 = ∑ i, max (q i - p i) 0)
    (hq : ∀ ⦃i⦄, q i < p i → 0 ≤ q i) : transitionMatrix p q ∈ rowStochastic R ι := by
  set Δ : R := ∑ k, max (q k - p k) 0 with hΔ
  -- The total surplus is the total deficit `Δ`, so an index with a surplus makes `Δ > 0`.
  have hΔpos {i : ι} (hi : q i < p i) : 0 < Δ :=
    hbal ▸ sum_pos' (fun j _ ↦ le_max_right _ _)
      ⟨i, mem_univ i, lt_max_of_lt_left (sub_pos.2 hi)⟩
  refine mem_rowStochastic.2 ⟨fun i j ↦ add_nonneg ?_ (mul_nonneg ?_ ?_), ?_⟩
  · rw [diagonal_apply]
    split_ifs with hij hi
    exacts [div_nonneg (hq hi) ((hq hi).trans hi.le), zero_le_one, le_rfl]
  · dsimp only
    split_ifs with hi
    exacts [div_nonneg (sub_nonneg.2 hi.le) ((hq hi).trans hi.le), le_rfl]
  · exact div_nonneg (le_max_right _ _) (sum_nonneg fun _ _ ↦ le_max_right _ _)
  -- Row `i` sums to its kept fraction plus its sent fraction times `∑ j, deficit j / Δ`.
  ext i
  simp only [transitionMatrix, add_mulVec, vecMulVec_mulVec, mulVec_diagonal, dotProduct_one,
    Pi.add_apply, Pi.smul_apply, Pi.one_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mul_one]
  rw [← sum_div, ← hΔ]
  split_ifs with hi
  · have hp : p i ≠ 0 := ((hq hi).trans_lt hi).ne'
    rw [div_self (hΔpos hi).ne']
    field_simp
    ring
  · rw [zero_mul, add_zero]

/-- If the total surplus of `p` over `q` equals the total deficit and `0 ≤ q i` wherever
`q i < p i`, then `transitionMatrix p q` maps `p` to `q`. -/
private theorem vecMul_transitionMatrix {p q : ι → R}
    (hbal : ∑ i, max (p i - q i) 0 = ∑ i, max (q i - p i) 0)
    (hq : ∀ ⦃i⦄, q i < p i → 0 ≤ q i) : p ᵥ* transitionMatrix p q = q := by
  set Δ : R := ∑ k, max (q k - p k) 0
  -- `p` sends the total surplus, which is `Δ`, to the deficit indices.
  have hsend : p ⬝ᵥ (fun i ↦ if q i < p i then (p i - q i) / p i else 0) = Δ := by
    rw [← hbal, dotProduct]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [max_eq_left (sub_nonneg.2 hi.le), mul_div_cancel₀ _ ((hq hi).trans_lt hi).ne']
    · rw [mul_zero, max_eq_right (sub_nonpos.2 (not_lt.1 hi))]
  ext j
  simp only [transitionMatrix, vecMul_add, vecMul_vecMulVec, hsend, vecMul_diagonal, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  -- `p j` keeps `min (p j) (q j)` and receives its deficit `max (q j - p j) 0`.
  have hkeep : p j * (if q j < p j then q j / p j else 1) = min (p j) (q j) := by
    split_ifs with hj
    · rw [min_eq_right hj.le, mul_div_cancel₀ _ ((hq hj).trans_lt hj).ne']
    · rw [mul_one, min_eq_left (not_lt.1 hj)]
  have hget : Δ * (max (q j - p j) 0 / Δ) = max (q j - p j) 0 := by
    rcases eq_or_ne Δ 0 with h0 | h0
    · rw [h0, zero_mul, eq_comm]
      exact (sum_eq_zero_iff_of_nonneg fun k _ ↦ le_max_right (q k - p k) 0).1 h0 j (mem_univ j)
    · exact mul_div_cancel₀ _ h0
  -- What `j` keeps and what it receives add up to `q j`.
  have hmin : min (p j) (q j) + max (q j - p j) 0 = q j := by
    rcases le_total (p j) (q j) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), add_sub_cancel]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), add_zero]
  rw [hkeep, hget, hmin]

/-- If `0 ≤ q i` when `q i < p i`, the mass that `transitionMatrix p q` sends off the diagonal from
`i` is `p i * (1 - M i i) = max (p i - q i) 0`. -/
private theorem mul_one_sub_transitionMatrix_self {p q : ι → R} {i : ι}
    (hqi : q i < p i → 0 ≤ q i) :
    p i * (1 - transitionMatrix p q i i) = max (p i - q i) 0 := by
  rw [transitionMatrix, Matrix.add_apply, diagonal_apply_eq, vecMulVec_apply]
  split_ifs with hi
  · have hp : p i ≠ 0 := ((hqi hi).trans_lt hi).ne'
    rw [max_eq_right (sub_nonpos.2 hi.le), zero_div, mul_zero, add_zero,
      max_eq_left (sub_nonneg.2 hi.le)]
    field_simp
  · rw [zero_mul, add_zero, sub_self, mul_zero, max_eq_right (sub_nonpos.2 (not_lt.1 hi))]

end TransitionMatrix

/-- Given vectors `p q : ι → R` over a linearly ordered field with equal total sum and `q i ≥ 0`
wherever `q i < p i`, there exists a row-stochastic matrix `M` satisfying `p ᵥ* M = q` such that
each index `i` transports mass `p i * (1 - M i i) = max (p i - q i) 0` off the diagonal. -/
theorem exists_mem_rowStochastic_vecMul_eq {R ι : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {p q : ι → R}
    (hsum : ∑ i, p i = ∑ i, q i) (hq : ∀ ⦃i⦄, q i < p i → 0 ≤ q i) :
    ∃ M ∈ rowStochastic R ι,
      p ᵥ* M = q ∧ ∀ i, p i * (1 - M i i) = max (p i - q i) 0 := by
  -- Equal sums make the total surplus of `p` over `q` equal to the total deficit.
  have hbal : ∑ i, max (p i - q i) 0 = ∑ i, max (q i - p i) 0 := by
    simpa only [neg_sub] using sum_max_neg_eq_sum_max univ (fun i ↦ q i - p i)
      (by rw [sum_sub_distrib, hsum, sub_self])
  exact ⟨transitionMatrix p q, transitionMatrix_mem_rowStochastic hbal hq,
    vecMul_transitionMatrix hbal hq, fun _ ↦ mul_one_sub_transitionMatrix_self fun h ↦ hq h⟩

end Matrix
