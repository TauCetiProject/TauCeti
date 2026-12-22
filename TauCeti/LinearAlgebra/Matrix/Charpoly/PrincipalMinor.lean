/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Characteristic polynomials of principal submatrices of order `n - 1`

For a square matrix `M` over a commutative ring and an index `i`, write `M[≠ i]` for the principal
submatrix obtained by deleting the row and the column of `i`. Its characteristic polynomial,
evaluated at `t`, is the principal minor of `t I - M` at `i`, which is the diagonal entry
`adj (t I - M) i i` of the adjugate. If `t I - M` has a right inverse `B` (over a field: if `t` is
not an eigenvalue of `M`, with `B` the resolvent `(t I - M)⁻¹`), the adjugate is `χ_M(t) • B`, so

`χ_{M[≠ i]}(t) = χ_M(t) * B i i`.

This is Cramer's rule for the diagonal entries of the resolvent. For the adjacency matrix of a
graph it expresses the characteristic polynomial of a vertex-deleted graph through the spectral
decomposition of the resolvent.

## Main results

* `Matrix.charpoly_submatrix_ne`: `χ_{M[≠ i]} = adj (X • 1 - M) i i`.
* `Matrix.eval_charpoly_submatrix_ne`: `χ_{M[≠ i]}(t) = adj (t I - M) i i`.
* `Matrix.eval_charpoly_submatrix_ne_of_mul_eq_one`: if `(t I - M) * B = 1`, then
  `χ_{M[≠ i]}(t) = χ_M(t) * B i i`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics
  and its Applications 66, Cambridge University Press (1997), Section 4.2, (4.2.7), p. 82.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of the principal submatrix of `M` obtained by deleting the row
and the column of `i` is the diagonal entry at `i` of the adjugate of the characteristic matrix
`X • 1 - M`. -/
theorem charpoly_submatrix_ne (M : Matrix n n R) (i : n) :
    (M.submatrix ((↑) : {j // j ≠ i} → n) (↑)).charpoly = M.charmatrix.adjugate i i := by
  rw [adjugate_apply_self_eq_det_submatrix, charpoly, charmatrix_submatrix _ Subtype.val_injective]

/-- The characteristic polynomial of the principal submatrix of `M` obtained by deleting the row
and the column of `i`, evaluated at `t`, is the diagonal entry at `i` of the adjugate of
`t I - M`. -/
theorem eval_charpoly_submatrix_ne (M : Matrix n n R) (i : n) (t : R) :
    (M.submatrix ((↑) : {j // j ≠ i} → n) (↑)).charpoly.eval t = (scalar n t - M).adjugate i i := by
  have h := congrFun₂ ((Polynomial.evalRingHom t).map_adjugate M.charmatrix) i i
  rwa [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom,
    map_eval_charmatrix, map_apply, ← charpoly_submatrix_ne] at h

/-- **Cramer's rule for the diagonal of the resolvent.** If `B` is a right inverse of `t I - M`,
the characteristic polynomial of the principal submatrix of `M` obtained by deleting the row and
the column of `i`, evaluated at `t`, is `χ_M(t) * B i i`. -/
theorem eval_charpoly_submatrix_ne_of_mul_eq_one {M B : Matrix n n R} {t : R}
    (h : (scalar n t - M) * B = 1) (i : n) :
    (M.submatrix ((↑) : {j // j ≠ i} → n) (↑)).charpoly.eval t = M.charpoly.eval t * B i i := by
  rw [eval_charpoly_submatrix_ne, adjugate_eq_det_smul_of_mul_eq_one h, eval_charpoly,
    Matrix.smul_apply, smul_eq_mul]

end Matrix
