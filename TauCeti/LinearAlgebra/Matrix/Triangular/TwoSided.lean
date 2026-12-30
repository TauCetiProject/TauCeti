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

For block triangular outer factors with independently ordered row and column labels,
each product entry depends on the middle matrix only in rows whose labels are at least
the chosen row label and columns whose labels are at most the chosen column label.

## Main results

* `Matrix.BlockTriangular.mul_mul_apply_congr` gives equality of product entries when
  the middle matrices agree on the relevant rectangle.
* `Matrix.BlockTriangular.mul_mul_apply_of_apply_eq_zero`: the entry `(i, j)` of `b * y * c` is
  `b i i * y i j * c j j` when `y` vanishes further below the diagonal than `(i, j)`.

## Provenance

The rectangular comparison generalizes the argument in
`TauCeti.AgreesWithStringMap.mul_mul_apply` from
`IndefiniteUnitaryGroup/Graded/Bessel/Agrees.lean` at `feb454ca0870`.

Adapted from `New.IsBorelMatrix.mul_mul_inv_apply` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), for any block triangular `b` and `c` over a semiring in
place of a Borel matrix and its inverse over `ℂ`.
-/

public section

namespace Matrix

/-- If `B` and `C` are block triangular, the entry `(i, j)` of `B * M * C` depends only on `M`
in rows whose block labels are at least that of `i` and columns whose block labels are at most
that of `j`. If `M` and `N` agree on these entries, the product entries agree. -/
theorem BlockTriangular.mul_mul_apply_congr {ι κ A α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype κ] [Fintype ι] [NonUnitalNonAssocSemiring A] {row : κ → α} {col : ι → β}
    {B : Matrix κ κ A} {C : Matrix ι ι A} (hB : B.BlockTriangular row)
    (hC : C.BlockTriangular col) {M N : Matrix κ ι A} {i : κ} {j : ι}
    (hMN : ∀ k l, row i ≤ row k → col l ≤ col j → M k l = N k l) :
    (B * M * C) i j = (B * N * C) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases le_or_gt (col l) (col j) with hl | hl
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_or_gt (row i) (row k) with hk | hk
    · rw [hMN k l hk hl]
    · rw [hB hk, zero_mul, zero_mul]
  · rw [hC hl, mul_zero, mul_zero]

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
