/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# Column flags of the QR algorithm

Let `B`, `Q`, `R` be the iterates and factors of a QR iteration started at a nonsingular square
matrix `A`, and let `P k = Q 0 * ⋯ * Q (k - 1)` be the accumulated unitary factor. Since
`A ^ k = P k * U k` with `U k` upper triangular and nonsingular, and an upper triangular
nonsingular matrix maps the span of the first `j` coordinate vectors onto itself, the first `j`
columns of `P k` span the image under `A ^ k` of the first `j` coordinate vectors, for every
`j ≤ n`. So the QR algorithm carries out subspace iteration on the whole standard flag at once.
The hypothesis `det A ≠ 0` is needed: for `A = diag(0, 1)` the image of the first coordinate line
under `A` is `0`, while the first column of `P 1` spans a line.

## Main results

* `TauCeti.IsQRIteration.span_accumulatedQ_cols`: the column flags of `P k` are the images
  under `A ^ k` of the standard flag.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (6.6.4.6), p. 418.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 28, p. 215.
-/

public section

namespace TauCeti

open Matrix Module

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Column flags of the QR algorithm.** For nonsingular `A`, the first `j` columns of the
accumulated unitary factor `P k = Q 0 * ⋯ * Q (k - 1)` of a QR iteration span the image under
`A ^ k` of the first `j` coordinate vectors, for every `j ≤ n`. -/
theorem IsQRIteration.span_accumulatedQ_cols {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.det ≠ 0)
    {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} (h : IsQRIteration A B Q R) (k j : ℕ) (hj : j ≤ n) :
    Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (accumulatedQ Q k).toEuclideanLin (EuclideanSpace.single (Fin.castLE hj i) 1)) =
      (Submodule.span 𝕜 (Set.range fun i : Fin j ↦
        (EuclideanSpace.single (Fin.castLE hj i) (1 : 𝕜)))).map (A ^ k).toEuclideanLin := by
  set b := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
  have hV : Submodule.span 𝕜 (Set.range fun i : Fin j ↦
      (EuclideanSpace.single (Fin.castLE hj i) (1 : 𝕜))) = b.flag ⟨j, Nat.lt_succ_of_le hj⟩ := by
    simp [b, Basis.flag_eq_span_range_castLE b hj]
  have hU : IsUnit (accumulatedR R k).det := by
    have hdet := congrArg det (h.pow_eq_accumulatedQ_mul_accumulatedR k)
    rw [det_pow, det_mul] at hdet
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul (hdet ▸ pow_ne_zero k hA))
  rw [Set.range_comp' (accumulatedQ Q k).toEuclideanLin, ← Submodule.map_span, hV,
    h.pow_eq_accumulatedQ_mul_accumulatedR, toEuclideanLin_eq_toLin_orthonormal, toLin_mul b b b,
    Submodule.map_comp, (h.isUpperTriangular_accumulatedR k).map_toLin_flag b hU]

end TauCeti
