/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Principal minors of unitary matrices

Let `k` be a square matrix over `ℝ` or `ℂ`, `s` a finite set of its indices and
`A = k.toBlock (· ∈ s) (· ∈ s)` the principal submatrix on `s`, so that the principal minor
`k.principalMinor s` is `det A`. Let `B = k.toBlock (· ∈ s) (· ∉ s)` be the off-diagonal block on
the same rows. Each row of `k` indexed by `s` is the concatenation of the corresponding rows of `A`
and `B`, so if these rows of `k` are orthonormal, then their Gram matrix is `A Aᴴ + B Bᴴ = 1`.
Applying `λ ≤ exp (λ - 1)` to the eigenvalues of `A Aᴴ` gives

`‖det A‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`,

with the Frobenius norm on the right. So a principal minor of a matrix with orthonormal rows is
exponentially small in the mass that these rows carry outside the block.

For a unitary matrix `k` both off-diagonal blocks have the same Frobenius norm
(`Matrix.frobenius_norm_toBlock_not_left_eq_toBlock_not_right_of_mem_unitaryGroup`), and the
squared Frobenius norm of the commutator `⁅P, k⁆` of `k` with the coordinate projection `P` onto
`s` is the sum of the squared Frobenius norms of the two off-diagonal blocks
(`Matrix.frobenius_norm_lie_diagonal_ite_sq`). Hence

`‖det A‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.

This bounds the principal minors of `k` away from the unitary matrices that commute with `P`. Such
minors occur in Flensted-Jensen's formula for the coefficients of the discrete series of
`U(p, q)`, which are means over the maximal compact subgroup of quotients of products of principal
minors.

## Main results

* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq`: if the rows of `k` indexed
  by `s` are orthonormal, `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2)`.
* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two`: for unitary `k`,
  `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.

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

/-- **Principal minors of matrices with orthonormal rows.** If the rows of `k` indexed by `s` are
orthonormal, the principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`, where `B` is the block of `k` on the rows in `s` and
the columns not in `s`, with its Frobenius norm. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq {k : Matrix n n 𝕜}
    {s : Finset n} (hk : (k * kᴴ).toBlock (· ∈ s) (· ∈ s) = 1) :
    ‖k.principalMinor s‖ ^ 2 ≤ Real.exp (-‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2) := by
  -- Concatenating corresponding rows of `A` and `B` gives the orthonormal rows of `k` in `s`.
  have hAB : k.toBlock (· ∈ s) (· ∈ s) * (k.toBlock (· ∈ s) (· ∈ s))ᴴ =
      1 - k.toBlock (· ∈ s) (· ∉ s) * (k.toBlock (· ∈ s) (· ∉ s))ᴴ := by
    rw [eq_sub_iff_add_eq, ← hk, toBlock_mul_eq_add (· ∈ s) (· ∈ s) (· ∈ s) k kᴴ]
    simp only [toBlock, ← conjTranspose_submatrix]
    -- The products use two `Fintype` instances on `{i // i ∈ s}`: the one of `Finset` and the one
    -- of `Subtype`.
    congr!
  rw [principalMinor_def]
  set A := k.toBlock (· ∈ s) (· ∈ s)
  set B := k.toBlock (· ∈ s) (· ∉ s)
  have hdet : RCLike.re (A * Aᴴ).det = ‖A.det‖ ^ 2 := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have htr : RCLike.re (A * Aᴴ).trace - Fintype.card s = -‖B‖ ^ 2 := by
    rw [hAB, trace_sub, trace_one, map_sub, RCLike.natCast_re,
      re_trace_mul_conjTranspose_self_eq_frobenius_norm_sq]
    ring
  rw [show k.submatrix (Subtype.val : s → n) Subtype.val = A from rfl, ← hdet, ← htr]
  exact (posSemidef_self_mul_conjTranspose A).re_det_le_exp_re_trace_sub_card

/-- **Principal minors of unitary matrices.** For a unitary matrix `k` and the coordinate
projection `P` onto a finite set `s` of indices, the principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the commutator. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two {k : Matrix n n 𝕜}
    (hk : k ∈ unitaryGroup n 𝕜) (s : Finset n) :
    ‖k.principalMinor s‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if i ∈ s then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  have hrow : (k * kᴴ).toBlock (· ∈ s) (· ∈ s) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hk, toBlock_one_self]
  rw [frobenius_norm_lie_diagonal_ite_sq k (· ∈ s),
    frobenius_norm_toBlock_not_left_eq_toBlock_not_right_of_mem_unitaryGroup hk, neg_div,
    add_self_div_two]
  -- The Frobenius norms differ only in the `Fintype` instances on `{i // i ∈ s}`; unfolding them
  -- to sums of entries exposes these instances to `congr!`.
  convert norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq hrow using 4
  simp only [frobenius_norm_def]
  congr!

end Matrix
