/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Principal minors of unitary matrices

Let `k` be a square matrix over `ℝ` or `ℂ`, `p` a predicate on its indices and
`A = k.toBlock p p` the principal submatrix on the indices satisfying `p`. Let
`B = k.toBlock p (¬ p)` be the off-diagonal block on the same rows. Each row of `k` indexed by `p`
is the concatenation of the corresponding rows of `A` and `B`, so if these rows of `k` are
orthonormal, then their Gram matrix is `A Aᴴ + B Bᴴ = 1`. Applying `λ ≤ exp (λ - 1)` to the
eigenvalues of `A Aᴴ` gives

`‖det A‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`,

with the Frobenius norm on the right. So a principal minor of a matrix with orthonormal rows is
exponentially small in the mass that these rows carry outside the block.

For a unitary matrix `k` both off-diagonal blocks have the same Frobenius norm
(`Matrix.frobenius_norm_toBlock_not_eq_of_mem_unitaryGroup`), and together they make up the
commutator of `k` with the coordinate projection `P` onto the indices satisfying `p`
(`Matrix.frobenius_norm_lie_diagonal_ite_sq`). Hence

`‖det A‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.

This bounds the principal minors of `k` away from the unitary matrices that commute with `P`. Such
minors occur in Flensted-Jensen's formula for the coefficients of the discrete series of
`U(p, q)`, which are means over the maximal compact subgroup of quotients of products of principal
minors.

## Main results

* `Matrix.norm_det_toBlock_sq_le_exp_neg_frobenius_norm_toBlock_sq`: if the rows of `k` indexed
  by `p` are orthonormal, `‖det A‖ ^ 2 ≤ exp (-‖k.toBlock p (¬ p)‖ ^ 2)`.
* `Matrix.norm_det_toBlock_sq_le_exp_neg_frobenius_norm_lie_sq_div_two`: for unitary `k`,
  `‖det A‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.

## References

* The bound for unitary matrices is adapted from the shorter formal proof of the Riemann
  hypothesis for Dirichlet `L`-functions (https://github.com/lsernau/grh-lean, commit
  `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/New/Appendix/DiscreteSeries/OneMinor.lean`, declaration
  `New.DiscreteSeries.norm_principalMinor_sq_le_exp`.
-/

public section

open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Principal minors of matrices with orthonormal rows.** If the rows of `k` indexed by `p` are
orthonormal, the principal minor on `p` satisfies `‖det A‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`, where `B` is
the block of `k` on the rows in `p` and the columns not in `p`, with its Frobenius norm. -/
theorem norm_det_toBlock_sq_le_exp_neg_frobenius_norm_toBlock_sq {k : Matrix n n 𝕜}
    {p : n → Prop} [DecidablePred p] (hk : (k * kᴴ).toBlock p p = 1) :
    ‖(k.toBlock p p).det‖ ^ 2 ≤ Real.exp (-‖k.toBlock p fun i ↦ ¬p i‖ ^ 2) := by
  -- Concatenating corresponding rows of `A` and `B` gives the orthonormal rows of `k` in `p`.
  have hAB : k.toBlock p p * (k.toBlock p p)ᴴ =
      1 - (k.toBlock p fun i ↦ ¬p i) * (k.toBlock p fun i ↦ ¬p i)ᴴ := by
    rw [eq_sub_iff_add_eq, ← hk, toBlock_mul_eq_add p p p k kᴴ]
    simp only [toBlock, ← conjTranspose_submatrix]
  set A := k.toBlock p p
  set B := k.toBlock p fun i ↦ ¬p i
  have hdet : RCLike.re (A * Aᴴ).det = ‖A.det‖ ^ 2 := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have htr : RCLike.re (A * Aᴴ).trace - Fintype.card {i // p i} = -‖B‖ ^ 2 := by
    rw [hAB, trace_sub, trace_one, map_sub, RCLike.natCast_re, trace_mul_comm,
      re_trace_conjTranspose_mul_self]
    ring
  rw [← hdet, ← htr]
  exact (posSemidef_self_mul_conjTranspose A).re_det_le_exp_re_trace_sub_card

/-- **Principal minors of unitary matrices.** For a unitary matrix `k` and the coordinate
projection `P` onto the indices satisfying `p`, the principal minor of `k` on `p` satisfies
`‖det A‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the commutator. -/
theorem norm_det_toBlock_sq_le_exp_neg_frobenius_norm_lie_sq_div_two {k : Matrix n n 𝕜}
    (hk : k ∈ unitaryGroup n 𝕜) (p : n → Prop) [DecidablePred p] :
    ‖(k.toBlock p p).det‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if p i then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  have hrow : (k * kᴴ).toBlock p p = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hk, toBlock_one_self]
  rw [frobenius_norm_lie_diagonal_ite_sq, frobenius_norm_toBlock_not_eq_of_mem_unitaryGroup hk,
    neg_div, add_self_div_two]
  exact norm_det_toBlock_sq_le_exp_neg_frobenius_norm_toBlock_sq hrow

end Matrix
