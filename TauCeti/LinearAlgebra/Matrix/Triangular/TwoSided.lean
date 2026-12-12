/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Entries of two-sided products with block triangular matrices

Let `o : ι → ℤ` be injective and `b`, `c` block triangular for `o`, so that `b k l = 0` and
`c k l = 0` whenever `o l < o k`. Multiplying a matrix `y` on the left by `b` and on the right by
`c` changes its entry `(i, j)` only by entries of `y` further below the diagonal, in the sense
that `o i - o j < o k - o l`. So if `y` vanishes at all of those entries, then the entry `(i, j)`
of `b * y * c` is `b i i * y i j * c j j`.

## Main results

* `Matrix.BlockTriangular.mul_mul_apply_of_apply_eq_zero`: the entry `(i, j)` of `b * y * c` is
  `b i i * y i j * c j j` when `y` vanishes further below the diagonal than `(i, j)`.

## Provenance

Adapted from `New.IsBorelMatrix.mul_mul_inv_apply` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), for any block triangular `b` and `c` over a semiring in
place of a Borel matrix and its inverse over `ℂ`.
-/

public section

namespace Matrix

/-- Let `o` be injective and `b`, `c` block triangular for `o`. If `y` vanishes at all entries
further below the diagonal than `(i, j)`, then the entry `(i, j)` of `b * y * c` is
`b i i * y i j * c j j`. -/
theorem BlockTriangular.mul_mul_apply_of_apply_eq_zero {ι R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] {o : ι → ℤ} (ho : Function.Injective o) {b c y : Matrix ι ι R}
    (hb : b.BlockTriangular o) (hc : c.BlockTriangular o) {i j : ι}
    (hy : ∀ k l : ι, o i - o j < o k - o l → y k l = 0) :
    (b * y * c) i j = b i i * y i j * c j j := by
  simp_rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_product']
  refine Finset.sum_eq_single_of_mem (j, i) (by simp) fun p _ h_ne ↦ ?_
  obtain ⟨l, k⟩ := p
  -- An outer factor vanishes unless `o i ≤ o k` and `o l ≤ o j`; then `y k l` vanishes.
  by_cases hk : o k < o i
  · simp [hb hk]
  by_cases hl : o j < o l
  · simp [hc hl]
  have h_further : o i - o j < o k - o l := by
    rcases (not_lt.1 hk).lt_or_eq with hk' | hk'
    · omega
    rcases (not_lt.1 hl).lt_or_eq with hl' | hl'
    · omega
    exact absurd (Prod.ext (ho hl') (ho hk').symm) h_ne
  simp [hy k l h_further]

end Matrix
