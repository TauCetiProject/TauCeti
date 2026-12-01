/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.Analysis.Matrix.Polar
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Principal minors of unitary matrices

Let `k` be a square matrix over `ℝ` or `ℂ`, `s` a finite set of its indices and
`A = k.toBlock (· ∈ s) (· ∈ s)` the principal submatrix on `s`, so that the principal minor
`k.principalMinor s` is `det A`. Let `B = k.toBlock (· ∈ s) (· ∉ s)` be the off-diagonal block on
the same rows. Each row of `k` indexed by `s` is the concatenation of the corresponding rows of `A`
and `B`, so the Gram matrix of these rows of `k` is `A Aᴴ + B Bᴴ`. If its real trace, the sum of the
squared norms of these rows, is at most the number `#s` of these rows (as for orthonormal rows,
whose Gram matrix is `1`), then applying `λ ≤ exp (λ - 1)` to the eigenvalues of `A Aᴴ` gives

`‖det A‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`,

with the Frobenius norm on the right. So a principal minor of a matrix with orthonormal rows is
exponentially small in the mass that these rows carry outside the block.

For a unitary, or more generally normal, matrix `k` both off-diagonal blocks have the same
Frobenius norm (`Matrix.frobenius_norm_toBlock_not_left_eq_toBlock_not_right`), and the
squared Frobenius norm of the commutator `⁅P, k⁆` of `k` with the coordinate projection `P` onto
`s` is the sum of the squared Frobenius norms of the two off-diagonal blocks
(`Matrix.frobenius_norm_lie_diagonal_ite_sq`). Hence

`‖det A‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.

This bounds the principal minors of `k` away from the unitary matrices that commute with `P`. Such
minors occur in Flensted-Jensen's formula for the coefficients of the discrete series of
`U(p, q)`, which are means over the maximal compact subgroup of quotients of products of principal
minors.

## Main results

* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq`: if the squared norms of
  the rows of `k` indexed by `s` sum to at most `#s`, for instance if these rows are orthonormal,
  `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2)`.
* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two`: for normal `k` whose
  rows indexed by `s` satisfy the same bound, `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.
* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup`:
  the same bound for unitary `k`.

## References

* The bound for unitary matrices is adapted from the shorter formal proof of the Riemann
  hypothesis for Dirichlet `L`-functions (https://github.com/lsernau/grh-lean, commit
  `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/New/Appendix/DiscreteSeries/OneMinor.lean`, declaration
  `New.DiscreteSeries.norm_principalMinor_sq_le_exp`.
-/

public section

open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Principal minors of matrices with short rows.** If the rows of `k` indexed by `s` have
squared norms summing to at most the number `#s` of these rows, as for orthonormal rows, the
principal minor of `k` on `s` satisfies `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`, where `B` is
the block of `k` on the rows in `s` and the columns not in `s`, with its Frobenius norm. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq {k : Matrix n n 𝕜}
    {s : Finset n} (hk : RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace ≤ s.card) :
    ‖k.principalMinor s‖ ^ 2 ≤ Real.exp (-‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2) := by
  rw [principalMinor_def, ← toBlock.eq_1 k (· ∈ s) (· ∈ s)]
  set A := k.toBlock (· ∈ s) (· ∈ s)
  set B := k.toBlock (· ∈ s) (· ∉ s)
  -- Each row of `k` in `s` is the concatenation of the corresponding rows of `A` and `B`.
  have hAB : RCLike.re (A * Aᴴ).trace + ‖B‖ ^ 2 =
      RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace := by
    rw [toBlock_mul_eq_add (· ∈ s) (· ∈ s) (· ∈ s) k kᴴ]
    simp only [A, B, toBlock, ← conjTranspose_submatrix, trace_add, map_add,
      re_trace_mul_conjTranspose_self, ← frobenius_norm_sq_eq_sum_norm_sq]
    -- The norms use two `Fintype` instances on `{i // i ∈ s}`: the one of `Finset` and the one
    -- of `Subtype`.
    congr!
  have hdet : RCLike.re (A * Aᴴ).det = ‖A.det‖ ^ 2 := by
    rw [← star_eq_conjTranspose, det_mul_star, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← hdet]
  refine (posSemidef_self_mul_conjTranspose A).re_det_le_exp_re_trace_sub_card.trans ?_
  rw [Fintype.card_coe, Real.exp_le_exp]
  linarith

/-- **Principal minors of normal matrices with short rows.** For a normal matrix `k` whose rows
indexed by a finite set `s` have squared norms summing to at most `#s`, and the coordinate
projection `P` onto `s`, the principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the commutator. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two {k : Matrix n n 𝕜}
    [IsStarNormal k] {s : Finset n}
    (hk : RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace ≤ s.card) :
    ‖k.principalMinor s‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if i ∈ s then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  rw [frobenius_norm_lie_diagonal_ite_sq k (· ∈ s),
    frobenius_norm_toBlock_not_left_eq_toBlock_not_right, neg_div, add_self_div_two]
  -- The Frobenius norms differ only in the `Fintype` instances on `{i // i ∈ s}`; unfolding them
  -- to sums of entries exposes these instances to `congr!`.
  convert norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq hk using 4
  simp only [frobenius_norm_def]
  congr!

/-- **Principal minors of unitary matrices.** For a unitary matrix `k` and the coordinate
projection `P` onto a finite set `s` of indices, the principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the commutator. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup
    {k : Matrix n n 𝕜} (hk : k ∈ unitaryGroup n 𝕜) (s : Finset n) :
    ‖k.principalMinor s‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if i ∈ s then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  have := isStarNormal_of_mem_unitary hk
  refine norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two ?_
  rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hk, toBlock_one_self, trace_one,
    Fintype.card_coe, RCLike.natCast_re]

end Matrix
