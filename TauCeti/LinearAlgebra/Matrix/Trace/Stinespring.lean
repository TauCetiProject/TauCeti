/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# The Stinespring form of a Kraus map

A finite family of matrices `K j`, possibly rectangular, is stacked into the single matrix
`V = ∑ j, K j ⊗ e_j`. The map `X ↦ ∑ j, K j * X * (K j)ᴴ` is then the conjugation
`X ↦ V * X * Vᴴ` followed by a partial trace, and `Vᴴ * V = ∑ j, (K j)ᴴ * K j`. In particular `V` is
an isometry if this sum is `1`.

## Main definitions

* `Matrix.stinespringMatrix`: the matrix `∑ j, K j ⊗ e_j`.

## Main results

* `Matrix.conjTranspose_stinespringMatrix_mul_self`: `Vᴴ * V = ∑ j, (K j)ᴴ * K j`.
* `Matrix.partialTraceRight_stinespringMatrix_mul_mul_conjTranspose`: the partial trace of
  `V * X * Vᴴ` is `∑ j, K j * X * (K j)ᴴ`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Section 2.2.
-/

public section

namespace Matrix

variable {R ι κ J : Type*}

/-- The matrix `∑ j, K j ⊗ e_j` from `ι` to `κ × J` of a family of matrices `K j` from `ι` to `κ`:
its entry at `((k, j), i)` is `K j k i`. -/
def stinespringMatrix (K : J → Matrix κ ι R) : Matrix (κ × J) ι R :=
  of fun p i ↦ K p.2 p.1 i

@[simp]
theorem stinespringMatrix_apply (K : J → Matrix κ ι R) (p : κ × J) (i : ι) :
    stinespringMatrix K p i = K p.2 p.1 i := by
  rw [stinespringMatrix, of_apply]

/-- The Gram matrix of `stinespringMatrix K` is `∑ j, (K j)ᴴ * K j`. In particular the
Stinespring matrix of a trace-preserving Kraus family is an isometry. -/
theorem conjTranspose_stinespringMatrix_mul_self [NonUnitalNonAssocSemiring R] [Star R] [Fintype κ]
    [Fintype J] (K : J → Matrix κ ι R) :
    (stinespringMatrix K)ᴴ * stinespringMatrix K = ∑ j, (K j)ᴴ * K j := by
  ext i i'
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespringMatrix_apply,
    Fintype.sum_prod_type_right, Matrix.sum_apply]

/-- Conjugation by `stinespringMatrix K` followed by the partial trace over the index of the family
is the map `X ↦ ∑ j, K j * X * (K j)ᴴ`. -/
theorem partialTraceRight_stinespringMatrix_mul_mul_conjTranspose [NonUnitalNonAssocSemiring R]
    [Star R] [Fintype ι] [Fintype J] (K : J → Matrix κ ι R) (X : Matrix ι ι R) :
    (stinespringMatrix K * X * (stinespringMatrix K)ᴴ).partialTraceRight =
      ∑ j, K j * X * (K j)ᴴ := by
  ext k k'
  simp only [partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply,
    stinespringMatrix_apply, Matrix.sum_apply]

end Matrix
