/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Ring.Idempotent

/-!
# Rectangular partial isometries

A rectangular matrix over a star-ordered ring with proper star whose initial Gram matrix is
idempotent satisfies the partial-isometry identity. This file records both the algebraic support
identities for rectangular matrices `vᴴ * v = p`, `v * vᴴ = q` with `v * p = v`, and the
proper-star partial-isometry identity over a star-ordered ring with `IsProperStar`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, §4.6.
-/

public section

namespace Matrix

section NonUnitalNonAssocSemiring

variable {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring R] [StarRing R]

/-- If `vᴴ * v = p` and `v * p = v`, then `p * vᴴ = vᴴ`. -/
theorem mul_conjTranspose_eq_self_of_mul_eq {p : Matrix m m R} {v : Matrix n m R}
    (hvp : vᴴ * v = p) (hv : v * p = v) : p * vᴴ = vᴴ := by
  have hpH : pᴴ = p := by rw [← hvp, conjTranspose_mul, conjTranspose_conjTranspose]
  simpa [hpH] using congrArg conjTranspose hv

end NonUnitalNonAssocSemiring

section NonUnitalSemiring

variable {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalSemiring R] [StarRing R]

/-- If `vᴴ * v = p`, `v * vᴴ = q`, and `v * p = v`, then `q * v = v`. -/
theorem mul_eq_self_of_mul_conjTranspose_eq {p : Matrix m m R} {q : Matrix n n R} {v : Matrix n m R}
    (hvp : vᴴ * v = p) (hvq : v * vᴴ = q) (hv : v * p = v) : q * v = v := by
  rw [← hvq, Matrix.mul_assoc, hvp, hv]

/-- If `vᴴ * v = p`, `v * vᴴ = q`, and `v * p = v`, then `vᴴ * q = vᴴ`. -/
theorem conjTranspose_mul_eq_self_of_mul_eq {p : Matrix m m R} {q : Matrix n n R} {v : Matrix n m R}
    (hvp : vᴴ * v = p) (hvq : v * vᴴ = q) (hv : v * p = v) : vᴴ * q = vᴴ := by
  have hqH : qᴴ = q := by rw [← hvq, conjTranspose_mul, conjTranspose_conjTranspose]
  simpa [hqH] using congrArg conjTranspose (mul_eq_self_of_mul_conjTranspose_eq hvp hvq hv)

/-- If `vᴴ * v = p`, `v * vᴴ = q`, and `v * p = v`, then `q` is idempotent. -/
theorem isIdempotentElem_of_mul_conjTranspose_eq {p : Matrix m m R} {q : Matrix n n R}
    {v : Matrix n m R} (hvp : vᴴ * v = p) (hvq : v * vᴴ = q) (hv : v * p = v) :
    IsIdempotentElem q := by
  rw [IsIdempotentElem, ← hvq, Matrix.mul_assoc, hvq,
    conjTranspose_mul_eq_self_of_mul_eq hvp hvq hv, hvq]

end NonUnitalSemiring

variable {m n R : Type*} [Fintype m] [Fintype n] [NonUnitalRing R] [StarRing R]
  [PartialOrder R] [StarOrderedRing R] [IsProperStar R]

/-- Over a star-ordered ring with `IsProperStar`, a rectangular matrix with idempotent initial Gram
matrix is a partial isometry. -/
theorem mul_conjTranspose_mul_self_of_isIdempotentElem (v : Matrix m n R)
    (hv : IsIdempotentElem (vᴴ * v)) : v * vᴴ * v = v := by
  apply sub_eq_zero.mp
  apply (conjTranspose_mul_self_eq_zero).mp
  have h : vᴴ * (v * (vᴴ * v)) = vᴴ * v := by
    simpa only [Matrix.mul_assoc] using hv.eq
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h, sub_self]

end Matrix
