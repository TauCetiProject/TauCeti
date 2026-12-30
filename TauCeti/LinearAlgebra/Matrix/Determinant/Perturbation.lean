/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant of `A + c • B` as a sum over sets of rows

The determinant is multilinear in the rows of a matrix, so for square matrices `A` and `B` over
a commutative ring, `det (A + B)` is the sum, over all sets `s` of row indices, of the determinant
of the matrix whose rows in `s` are those of `A` and whose other rows are those of `B`
(`Matrix.det_add_eq_sum`). Scaling `B` by `c` multiplies the term of `s` by `c` once for each row
outside `s` (`Matrix.det_add_smul_eq_sum`).

This expansion, due to M. Laurent, is how one bounds a determinant that is a small perturbation
of another: if `c` is small, the terms with many rows from `B` are small, and the other terms are
controlled by bounds on the determinants with many rows from `A`. The analytic form of this bound
is `Matrix.norm_det_add_smul_le`.

## Main results

* `Matrix.det_add_eq_sum`: `det (A + B)` is the sum over sets `s` of rows of the determinants
  with the rows of `A` on `s` and those of `B` elsewhere.
* `Matrix.det_add_smul_eq_sum`: `det (A + c • B)` is the same sum with the term of `s` weighted by
  `c ^ (n - #s)`, where `n` is the number of rows.

## References

* M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta Arith. 66
  (1994), 181–199.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  proof of Lemma 7.4.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **The determinant of a sum, expanded over sets of rows.** `det (A + B)` is the sum over all
sets `s` of row indices of the determinant of the matrix whose rows in `s` are those of `A` and
whose other rows are those of `B`. -/
theorem det_add_eq_sum (A B : Matrix n n R) :
    (A + B).det = ∑ s : Finset n, (of fun i ↦ if i ∈ s then A i else B i).det := by
  have h := (detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).map_add_univ (fun i ↦ A i) fun i ↦ B i
  -- `Matrix.det` is `detRowAlternating` evaluated on the rows, and `Finset.piecewise` is the
  -- row-wise `if`.
  exact h.trans (Finset.sum_congr rfl fun s _ ↦ rfl)

/-- **The determinant of a perturbation, expanded over sets of rows.** `det (A + c • B)` is the
sum over all sets `s` of row indices of `c ^ (n - #s)` times the determinant of the matrix whose
rows in `s` are those of `A` and whose other rows are those of `B`, where `n` is the number of
rows. -/
theorem det_add_smul_eq_sum (A B : Matrix n n R) (c : R) :
    (A + c • B).det = ∑ s : Finset n,
      c ^ (Fintype.card n - #s) * (of fun i ↦ if i ∈ s then A i else B i).det := by
  rw [det_add_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- The rows outside `s` are scaled by `c`: the matrix is a diagonal matrix times the unscaled one.
  have h : (of fun i ↦ if i ∈ s then A i else (c • B) i) =
      diagonal (fun i ↦ if i ∈ s then 1 else c) * of fun i ↦ if i ∈ s then A i else B i := by
    ext i j
    by_cases hi : i ∈ s <;> simp [hi]
  rw [h, det_mul, det_diagonal, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl]

end Matrix
