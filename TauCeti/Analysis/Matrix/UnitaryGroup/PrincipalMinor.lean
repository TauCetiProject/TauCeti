/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.Polar
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Principal minors of unitary matrices

Let `k` be a square matrix over `ℝ` or `ℂ`, `s` a finite set of its indices and
`A = k.toBlock (· ∈ s) (· ∈ s)` the principal submatrix on `s`, so that the principal minor
`k.principalMinor s` is `det A`. Let `B = k.toBlock (· ∈ s) (· ∉ s)` be the off-diagonal block on
the same rows. Each row of `k` indexed by `s` is the concatenation of the corresponding rows of `A`
and `B`, so the Gram matrix of these rows of `k` is `A Aᴴ + B Bᴴ`. If its real trace, the sum of the
squared norms of these rows, is at most the number `#s` of these rows (as for orthonormal rows,
whose Gram matrix is `1`), then the determinant–trace inequality
`Re det (A Aᴴ) ≤ exp (Re tr (A Aᴴ) - #s)` gives

`‖det A‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`,

with the Frobenius norm on the right. So a principal minor of a matrix with orthonormal rows is
exponentially small in the mass that these rows carry outside the block.

Let `C = k.toBlock (· ∉ s) (· ∈ s)` be the off-diagonal block on the columns in `s`. The squared
Frobenius norm of the commutator `⁅P, k⁆` of `k` with the coordinate projection `P` onto `s` is
`‖B‖ ^ 2 + ‖C‖ ^ 2` (`Matrix.frobenius_norm_lie_diagonal_ite_sq`). If the squared norms of the
rows and of the columns of `k` indexed by `s` sum to at most `2 * #s`, that is
`2 * ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 ≤ 2 * #s`, the same argument gives

`‖det A‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.

This holds for unitary `k`, and more generally for normal `k` whose rows indexed by `s` satisfy
the bound above: the diagonal blocks on `s` of `k kᴴ = kᴴ k` then have the same trace.

This bounds the principal minors of `k` away from the unitary matrices that commute with `P`. Such
minors occur in Flensted-Jensen's formula for the coefficients of the discrete series of
`U(p, q)`, which are means over the maximal compact subgroup of quotients of products of principal
minors.

## Main results

* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq`: if the squared norms of
  the rows of `k` indexed by `s` sum to at most `#s`, for instance if these rows are orthonormal,
  `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2)`.
* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two`: if the squared norms
  of the rows and of the columns of `k` indexed by `s` sum to at most `2 * #s`,
  `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`.
* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_isStarNormal`: the
  same bound for normal `k` whose rows indexed by `s` have squared norms summing to at most `#s`.
* `Matrix.norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup`:
  the same bound for unitary `k`.
* `Matrix.norm_principalMinor_le_one_of_mem_unitaryGroup`,
  `Matrix.norm_principalMinorProd_le_one_of_mem_unitaryGroup`: the principal minors of a unitary
  matrix, and the products of principal minors `Matrix.principalMinorProd` built from them,
  have norm at most `1`.
* `Matrix.norm_principalMinor_sq_add_norm_apply_sq_le_one_of_mem_unitaryGroup`: for unitary `u` and
  an entry `u i j` with exactly one of `i`, `j` in `s`,
  `‖u.principalMinor s‖ ^ 2 + ‖u i j‖ ^ 2 ≤ 1`.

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

/-- The principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (Re tr ((k * kᴴ)ₛₛ) - ‖B‖ ^ 2 - #s)`, where `B` is the block of
`k` on the rows in `s` and the columns not in `s`. Here `Re tr ((k * kᴴ)ₛₛ) - ‖B‖ ^ 2 = ‖A‖ ^ 2`
for the principal submatrix `A`, and `‖det A‖ ^ 2 = Re det (A * Aᴴ) ≤ exp (‖A‖ ^ 2 - #s)`. -/
private theorem norm_principalMinor_sq_le_exp_re_trace_sub_frobenius_norm_toBlock_sq_sub_card
    (k : Matrix n n 𝕜) (s : Finset n) :
    ‖k.principalMinor s‖ ^ 2 ≤ Real.exp (RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace -
      ‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2 - s.card) := by
  -- The blocks use two `Fintype` instances on `{i // i ∈ s}`: the one of `Finset` in the
  -- statement and the one of `Subtype` in `re_trace_toBlock_mul_conjTranspose_self`.
  have hrow := re_trace_toBlock_mul_conjTranspose_self k (· ∈ s) (· ∈ s)
  rw [Subsingleton.elim (Subtype.fintype (· ∈ s)) (Finset.Subtype.fintype s)] at hrow
  rw [principalMinor_def, ← toBlock.eq_1 k (· ∈ s) (· ∈ s), hrow, add_sub_cancel_right]
  set A := k.toBlock (· ∈ s) (· ∈ s)
  have hdet : RCLike.re (A * Aᴴ).det = ‖A.det‖ ^ 2 := by
    rw [← star_eq_conjTranspose, det_mul_star, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← hdet]
  refine (posSemidef_self_mul_conjTranspose A).re_det_le_exp_re_trace_sub_card.trans ?_
  rw [Fintype.card_coe, re_trace_mul_conjTranspose_self, ← frobenius_norm_sq_eq_sum_norm_sq]

/-- **Principal minors of matrices with short rows.** If the rows of `k` indexed by `s` have
squared norms summing to at most the number `#s` of these rows, as for orthonormal rows, the
principal minor of `k` on `s` satisfies `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖B‖ ^ 2)`, where `B` is
the block of `k` on the rows in `s` and the columns not in `s`, with its Frobenius norm. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_toBlock_sq {k : Matrix n n 𝕜}
    {s : Finset n} (hk : RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace ≤ s.card) :
    ‖k.principalMinor s‖ ^ 2 ≤ Real.exp (-‖k.toBlock (· ∈ s) (· ∉ s)‖ ^ 2) := by
  refine (norm_principalMinor_sq_le_exp_re_trace_sub_frobenius_norm_toBlock_sq_sub_card k s).trans
    (Real.exp_le_exp.mpr ?_)
  linarith

/-- **Principal minors of matrices with short rows and columns.** If the rows and the columns of
`k` indexed by a finite set `s` have squared norms summing to at most `2 * #s`, as for a unitary
matrix, then for the coordinate projection `P` onto `s` the principal minor of `k` on `s`
satisfies `‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the
commutator. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two {k : Matrix n n 𝕜}
    {s : Finset n}
    (hk : RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace +
      RCLike.re ((kᴴ * k).toBlock (· ∈ s) (· ∈ s)).trace ≤ 2 * s.card) :
    ‖k.principalMinor s‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if i ∈ s then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  refine (norm_principalMinor_sq_le_exp_re_trace_sub_frobenius_norm_toBlock_sq_sub_card k s).trans
    (Real.exp_le_exp.mpr ?_)
  -- The columns of `k` in `s` are the rows of `kᴴ` in `s`, made of the adjoints of the principal
  -- submatrix and of the block of `k` on the rows not in `s` and the columns in `s`.
  have hrow := re_trace_toBlock_mul_conjTranspose_self k (· ∈ s) (· ∈ s)
  have hcol := re_trace_toBlock_mul_conjTranspose_self kᴴ (· ∈ s) (· ∈ s)
  rw [conjTranspose_conjTranspose] at hcol
  rw [frobenius_norm_lie_diagonal_ite_sq k (· ∈ s)]
  -- As above, these lemmas use the `Fintype` instance of `Subtype` on `{i // i ∈ s}`.
  rw [Subsingleton.elim (Subtype.fintype (· ∈ s)) (Finset.Subtype.fintype s)] at hrow hcol ⊢
  simp only [toBlock, ← conjTranspose_submatrix, frobenius_norm_conjTranspose] at hrow hcol hk ⊢
  linarith

/-- **Principal minors of normal matrices with short rows.** For a normal matrix `k` whose rows
indexed by a finite set `s` have squared norms summing to at most `#s`, and the coordinate
projection `P` onto `s`, the principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the commutator. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_isStarNormal
    {k : Matrix n n 𝕜} [IsStarNormal k] {s : Finset n}
    (hk : RCLike.re ((k * kᴴ).toBlock (· ∈ s) (· ∈ s)).trace ≤ s.card) :
    ‖k.principalMinor s‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if i ∈ s then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  refine norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two ?_
  rw [← star_eq_conjTranspose, star_comm_self', star_eq_conjTranspose]
  linarith

/-- **Principal minors of unitary matrices.** For a unitary matrix `k` and the coordinate
projection `P` onto a finite set `s` of indices, the principal minor of `k` on `s` satisfies
`‖k.principalMinor s‖ ^ 2 ≤ exp (-‖⁅P, k⁆‖ ^ 2 / 2)`, with the Frobenius norm of the commutator. -/
theorem norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup
    {k : Matrix n n 𝕜} (hk : k ∈ unitaryGroup n 𝕜) (s : Finset n) :
    ‖k.principalMinor s‖ ^ 2 ≤
      Real.exp (-‖⁅diagonal fun i ↦ if i ∈ s then (1 : 𝕜) else 0, k⁆‖ ^ 2 / 2) := by
  have := isStarNormal_of_mem_unitary hk
  refine norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_isStarNormal ?_
  rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hk, toBlock_one_self, trace_one,
    Fintype.card_coe, RCLike.natCast_re]

/-- A principal minor of a unitary matrix has norm at most `1`. -/
theorem norm_principalMinor_le_one_of_mem_unitaryGroup {k : Matrix n n 𝕜}
    (hk : k ∈ unitaryGroup n 𝕜) (s : Finset n) : ‖k.principalMinor s‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp <|
    (norm_principalMinor_sq_le_exp_neg_frobenius_norm_lie_sq_div_two_of_mem_unitaryGroup hk s).trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        zero_le_two))

/-- The product of principal minors `m_w(k) = k.principalMinorProd w` of a unitary matrix `k`
has norm at most `1`. -/
theorem norm_principalMinorProd_le_one_of_mem_unitaryGroup {k : Matrix n n 𝕜}
    (hk : k ∈ unitaryGroup n 𝕜) (w : n → ℤ) : ‖k.principalMinorProd w‖ ≤ 1 := by
  have hdet : ‖k.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk)
  rw [principalMinorProd_def, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_).trans_eq
    Finset.prod_const_one
  rw [norm_div, apply_ite norm, hdet, norm_one, ite_self, div_one]
  exact norm_principalMinor_le_one_of_mem_unitaryGroup hk _

open Finset in
/-- **An entry outside the diagonal blocks.** Let `u` be unitary and `s` a set of indices. If
exactly one of `i` and `j` lies in `s`, then `‖u.principalMinor s‖ ^ 2 + ‖u i j‖ ^ 2 ≤ 1`. -/
theorem norm_principalMinor_sq_add_norm_apply_sq_le_one_of_mem_unitaryGroup {u : Matrix n n 𝕜}
    (hu : u ∈ unitaryGroup n 𝕜) {s : Finset n} {i j : n} (hij : i ∈ s ↔ j ∉ s) :
    ‖u.principalMinor s‖ ^ 2 + ‖u i j‖ ^ 2 ≤ 1 := by
  -- The columns of `u` are the rows of its transpose, so assume that the row `i` meets the block.
  wlog hi : i ∈ s generalizing u i j
  · simpa using this (transpose_mem_unitaryGroup_iff.2 hu) (i := j) (j := i) (by tauto) (by tauto)
  have hj : j ∉ s := hij.1 hi
  have hrow (a : n) : ∑ b, ‖u a b‖ ^ 2 = 1 := by
    simpa using (mem_doublyStochastic_iff_sum.1 (of_norm_sq_mem_doublyStochastic hu)).2.1 a
  -- `q a` is the part of the squared norm of the row `a` inside the block.
  let q (a : n) : ℝ := ∑ b ∈ s, ‖u a b‖ ^ 2
  have hq0 (a : n) : 0 ≤ q a := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq1 (a : n) : q a ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hrow a)
  have hqi : q i + ‖u i j‖ ^ 2 ≤ 1 := by
    rw [add_comm, ← sum_insert (f := fun b ↦ ‖u i b‖ ^ 2) hj]
    exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hrow i)
  -- Hadamard's inequality for the rows of the block.
  have hdet : ‖u.principalMinor s‖ ^ 2 ≤ ∏ a ∈ s, q a := by
    let A : Matrix s s 𝕜 := u.submatrix Subtype.val Subtype.val
    have hrows (a : s) : ‖WithLp.toLp 2 (A a)‖ ^ 2 = q a := by
      simp only [EuclideanSpace.norm_sq_eq, A, q, submatrix_apply]
      rw [sum_coe_sort s fun b ↦ ‖u a b‖ ^ 2]
    calc ‖u.principalMinor s‖ ^ 2 ≤ (∏ a : s, ‖WithLp.toLp 2 (A a)‖) ^ 2 := by
          rw [principalMinor_def]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_prod_norm_toLp A) 2
      _ = ∏ a ∈ s, q a := by simp only [← prod_pow, hrows, prod_coe_sort s q]
  have hprod : ∏ a ∈ s, q a ≤ q i := by
    rw [← mul_prod_erase s q hi]
    exact mul_le_of_le_one_right (hq0 i) (prod_le_one₀ (fun a _ ↦ hq0 a) fun a _ ↦ hq1 a)
  linarith

end Matrix
