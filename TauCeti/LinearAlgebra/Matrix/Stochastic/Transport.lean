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
whose off-diagonal mass at each index is exactly `p i * (1 - M i i) = max (p i - q i) 0`.

Any matrix with this off-diagonal mass keeps the mass `p i * M i i = min (p i) (q i)` on the
diagonal (`Matrix.mul_apply_self_eq_min_of_mul_one_sub_apply_self_eq`), and when `p` and `q` have
equal sums its total off-diagonal mass is half the `ℓ¹` distance between them
(`Matrix.two_mul_sum_mul_one_sub_apply_self_eq_sum_abs`). For probability distributions `p` and
`q`, such an `M` is the transition matrix of a maximal coupling: it keeps as much mass on the
diagonal as a coupling can, and its total off-diagonal mass is the total variation distance.

The proof builds one such matrix, whose entries are not part of the statement: an index `i` with
`q i < p i` keeps the fraction `q i / p i` of its mass and sends the rest to the indices with a
deficit, in proportion to their deficits `max (q j - p j) 0`, and every other index keeps all of
its mass.

## Main results

* `Matrix.exists_mem_rowStochastic_vecMul_eq`: a row-stochastic matrix mapping `p` to `q` with
  exact off-diagonal mass `p i * (1 - M i i) = max (p i - q i) 0`.
* `Matrix.mul_apply_self_eq_min_of_mul_one_sub_apply_self_eq`: such a matrix has diagonal mass
  `p i * M i i = min (p i) (q i)`.
* `Matrix.two_mul_sum_mul_one_sub_apply_self_eq_sum_abs`: if `p` and `q` have equal sums, twice
  the total off-diagonal mass of such a matrix is `∑ i, |p i - q i|`.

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

/-- For `p` and `q` with equal total sums and `0 ≤ q i` wherever `q i < p i`,
`transitionMatrix p q` is row-stochastic. -/
private theorem transitionMatrix_mem_rowStochastic {p q : ι → R}
    (hsum : ∑ i, p i = ∑ i, q i) (hq : ∀ ⦃i⦄, q i < p i → 0 ≤ q i) :
    transitionMatrix p q ∈ rowStochastic R ι := by
  set Δ : R := ∑ k, max (q k - p k) 0 with hΔ
  -- The total surplus equals the total deficit `Δ`, so an index with a surplus makes `Δ > 0`.
  have hbal : ∑ i, max (p i - q i) 0 = Δ := by
    simpa only [neg_sub] using sum_max_neg_eq_sum_max univ (fun i ↦ q i - p i)
      (by rw [sum_sub_distrib, hsum, sub_self])
  have hΔpos {i : ι} (hi : q i < p i) : 0 < Δ :=
    hbal ▸ sum_pos' (fun j _ ↦ le_max_right _ _)
      ⟨i, mem_univ i, lt_max_of_lt_left (sub_pos.2 hi)⟩
  refine ⟨fun i j ↦ add_nonneg ?_ (mul_nonneg ?_ ?_), ?_⟩
  · rw [diagonal_apply]
    split_ifs with hij hi
    exacts [div_nonneg (hq hi) ((hq hi).trans hi.le), zero_le_one, le_rfl]
  · dsimp only
    split_ifs with hi
    exacts [div_nonneg (sub_nonneg.2 hi.le) ((hq hi).trans hi.le), le_rfl]
  · exact div_nonneg (le_max_right _ _) (sum_nonneg fun _ _ ↦ le_max_right _ _)
  -- Row `i` sums to its kept fraction plus its sent fraction times `∑ j, deficit j / Δ`.
  ext i
  rw [transitionMatrix, add_mulVec, vecMulVec_mulVec, Pi.add_apply, mulVec_diagonal,
    Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dotProduct_one, ← sum_div,
    ← hΔ, Pi.one_apply, mul_one]
  split_ifs with hi
  · have hp : p i ≠ 0 := ((hq hi).trans_lt hi).ne'
    rw [div_self (hΔpos hi).ne']
    field_simp
    ring
  · rw [zero_mul, add_zero]

/-- For `p` and `q` with equal total sums and `0 ≤ q i` wherever `q i < p i`,
`transitionMatrix p q` maps `p` to `q`. -/
private theorem vecMul_transitionMatrix {p q : ι → R} (hsum : ∑ i, p i = ∑ i, q i)
    (hq : ∀ ⦃i⦄, q i < p i → 0 ≤ q i) : p ᵥ* transitionMatrix p q = q := by
  set Δ : R := ∑ k, max (q k - p k) 0
  have hbal : ∑ i, max (p i - q i) 0 = Δ := by
    simpa only [neg_sub] using sum_max_neg_eq_sum_max univ (fun i ↦ q i - p i)
      (by rw [sum_sub_distrib, hsum, sub_self])
  -- `p` sends the total surplus, which is `Δ`, to the deficit indices.
  have hsend : p ⬝ᵥ (fun i ↦ if q i < p i then (p i - q i) / p i else 0) = Δ := by
    rw [← hbal, dotProduct]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [max_eq_left (sub_nonneg.2 hi.le), mul_div_cancel₀ _ ((hq hi).trans_lt hi).ne']
    · rw [mul_zero, max_eq_right (sub_nonpos.2 (not_lt.1 hi))]
  ext j
  rw [transitionMatrix, vecMul_add, vecMul_vecMulVec, hsend, Pi.add_apply, vecMul_diagonal,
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
  rw [hkeep, hget, ← sub_self (q j), max_sub_sub_left, add_sub_cancel]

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
      p ᵥ* M = q ∧ ∀ i, p i * (1 - M i i) = max (p i - q i) 0 :=
  ⟨transitionMatrix p q, transitionMatrix_mem_rowStochastic hsum hq,
    vecMul_transitionMatrix hsum hq, fun _ ↦ mul_one_sub_transitionMatrix_self fun h ↦ hq h⟩

section OffDiagonalMass

variable {R ι : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R] {M : Matrix ι ι R}
  {p q : ι → R}

/-- A matrix that moves the mass `p i * (1 - M i i) = max (p i - q i) 0` off the diagonal at `i`
keeps the mass `min (p i) (q i)` on it. -/
theorem mul_apply_self_eq_min_of_mul_one_sub_apply_self_eq {i : ι}
    (h : p i * (1 - M i i) = max (p i - q i) 0) : p i * M i i = min (p i) (q i) := by
  -- `p i * M i i = p i - max (p i - q i) (p i - p i) = p i - (p i - min (q i) (p i))`.
  rw [← sub_sub_cancel (p i) (p i * M i i), ← mul_one_sub, h, ← sub_self (p i), max_sub_sub_left,
    sub_sub_cancel, min_comm]

/-- If `p` and `q` have equal sums, a matrix that moves the mass `max (p i - q i) 0` off the
diagonal at each `i` has total off-diagonal mass half the `ℓ¹` distance between `p` and `q`. -/
theorem two_mul_sum_mul_one_sub_apply_self_eq_sum_abs [Fintype ι]
    (hsum : ∑ i, p i = ∑ i, q i) (h : ∀ i, p i * (1 - M i i) = max (p i - q i) 0) :
    2 * ∑ i, p i * (1 - M i i) = ∑ i, |p i - q i| := by
  simp_rw [h, two_mul, ← two_nsmul]
  exact two_nsmul_sum_max_eq_sum_abs univ (fun i ↦ p i - q i)
    (by rw [sum_sub_distrib, hsum, sub_self])

end OffDiagonalMass

end Matrix
