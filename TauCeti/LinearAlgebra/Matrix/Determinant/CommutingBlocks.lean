/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Schur's determinant formula for commuting blocks

Let `A`, `B`, `C`, `D` be square matrices of the same size over a commutative ring, with
`A * C = C * A`. Then `det [[A, B], [C, D]] = det (A * D - C * B)`. No block needs to be
invertible.

Block multiplication gives `[[1, 0], [-C, A]] * [[A, B], [C, D]] = [[A, B], [0, A * D - C * B]]`,
so `det A * det [[A, B], [C, D]] = det A * det (A * D - C * B)`. To cancel `det A`, replace `A` by
the characteristic matrix `X • 1 + A` of `-A` over `R[X]`. It still commutes with `C`, and its
determinant is monic, so it is not a zero divisor. The evaluation at `X = 0` then gives the
formula for `A`.

## Main statements

* `Matrix.det_mul_det_fromBlocks_of_mul_comm`:
  `det A * det [[A, B], [C, D]] = det A * det (A * D - C * B)` if `A * C = C * A`.
* `Matrix.det_fromBlocks_of_mul_comm`: `det [[A, B], [C, D]] = det (A * D - C * B)` if
  `A * C = C * A`.

## References

* G. P. H. Styan, *Schur complements and linear statistical models*, in Proceedings of the
  First International Tampere Seminar on Linear Statistical Models and their Applications
  (1983), Department of Mathematical Sciences, University of Tampere (1985), 37-75, (1.6),
  pp. 39-40.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- If `A * C = C * A`, then `det A * det [[A, B], [C, D]] = det A * det (A * D - C * B)`. -/
theorem det_mul_det_fromBlocks_of_mul_comm {A B C D : Matrix n n R} (hAC : A * C = C * A) :
    A.det * (fromBlocks A B C D).det = A.det * (A * D - C * B).det := by
  have h : fromBlocks 1 0 (-C) A * fromBlocks A B C D = fromBlocks A B 0 (A * D - C * B) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp [hAC, neg_add_eq_sub]
  have hdet := congrArg det h
  rwa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul] at hdet

/-- **Schur's determinant formula for commuting blocks.** Over a commutative ring, if the square
blocks `A` and `C` commute, then `det [[A, B], [C, D]] = det (A * D - C * B)`. No block needs to
be invertible. -/
theorem det_fromBlocks_of_mul_comm {A B C D : Matrix n n R} (hAC : A * C = C * A) :
    (fromBlocks A B C D).det = (A * D - C * B).det := by
  -- Over `R[X]`, the characteristic matrix of `-A` commutes with `C` and has a monic determinant.
  have hcomm : charmatrix (-A) * C.map Polynomial.C = C.map Polynomial.C * charmatrix (-A) := by
    refine (scalar_commute _ (fun _ ↦ Commute.all _ _) _).sub_left ?_
    simp only [Commute, SemiconjBy, RingHom.mapMatrix_apply, ← Matrix.map_mul, Matrix.neg_mul,
      Matrix.mul_neg, hAC]
  have hpoly := (charpoly_monic (-A)).isRegular.left
    (det_mul_det_fromBlocks_of_mul_comm (B := B.map Polynomial.C) (D := D.map Polynomial.C) hcomm)
  -- Evaluate at `X = 0`.
  have hA : (charmatrix (-A)).map (Polynomial.evalRingHom 0) = A := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hmap (M : Matrix n n R) : (M.map Polynomial.C).map (Polynomial.evalRingHom 0) = M := by
    ext i j
    simp
  have heval := congrArg (Polynomial.evalRingHom 0) hpoly
  rw [RingHom.map_det, RingHom.map_det, map_sub, map_mul, map_mul] at heval
  simpa only [RingHom.mapMatrix_apply, fromBlocks_map, hA, hmap] using heval

end Matrix
