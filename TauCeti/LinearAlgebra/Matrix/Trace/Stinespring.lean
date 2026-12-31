/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block.Congruence
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# The Stinespring form of a Kraus map

A finite family of rectangular matrices `K j` gives the matrix `V = Matrix.rowStack K`,
that is, `V = ∑ j, K j ⊗ e_j`. The map `X ↦ ∑ j, K j * X * (K j)ᴴ` is then the conjugation
`X ↦ V * X * Vᴴ` followed by a partial trace, and `Vᴴ * V = ∑ j, (K j)ᴴ * K j`. In particular `V` is
an isometry if this sum is `1`.

On a product index the family `1 ⊗ₖ K j` acts on the second factor only. The partial trace over the
first factor turns this map into the map of the family `K`, and, if `∑ j, (K j)ᴴ * K j = 1`, the
partial trace over the second factor does not change.

## Main results

* `Matrix.partialTraceRight_rowStack_mul_mul_conjTranspose`: the partial trace of
  `V * X * Vᴴ` is `∑ j, K j * X * (K j)ᴴ`.
* `Matrix.sum_one_kronecker_mul_kronecker_mul_conjTranspose`: the family `1 ⊗ₖ K j` maps `A ⊗ₖ B`
  to `A ⊗ₖ ∑ j, K j * B * (K j)ᴴ`.
* `Matrix.partialTraceLeft_sum_one_kronecker_mul_mul_conjTranspose`,
  `Matrix.partialTraceRight_sum_one_kronecker_mul_mul_conjTranspose`: the partial traces of
  `∑ j, (1 ⊗ₖ K j) * Y * (1 ⊗ₖ K j)ᴴ`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Section 2.2.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R ι κ μ J : Type*}

/-- Conjugation by `rowStack K` followed by the partial trace over the index of the family
is the map `X ↦ ∑ j, K j * X * (K j)ᴴ`. -/
theorem partialTraceRight_rowStack_mul_mul_conjTranspose [NonUnitalNonAssocSemiring R]
    [Star R] [Fintype ι] [Fintype J] (K : J → Matrix κ ι R) (X : Matrix ι ι R) :
    (rowStack K * X * (rowStack K)ᴴ).partialTraceRight =
      ∑ j, K j * X * (K j)ᴴ := by
  ext k k'
  simp only [partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply,
    rowStack_apply, Matrix.sum_apply]

/-- The `(i, i')` block of `(1 ⊗ₖ K) * Y * (1 ⊗ₖ L)` is `K * Yᵢᵢ' * L`, where `Yᵢᵢ'` is the
`(i, i')` block of `Y`. -/
theorem one_kronecker_mul_mul_one_kronecker_apply [NonAssocSemiring R] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {ν : Type*} (K : Matrix μ κ R)
    (Y : Matrix (ι × κ) (ι × κ) R) (L : Matrix κ ν R) (i i' : ι) (a : μ) (a' : ν) :
    ((1 : Matrix ι ι R) ⊗ₖ K * Y * (1 : Matrix ι ι R) ⊗ₖ L) (i, a) (i', a') =
      (K * Y.submatrix (i, ·) (i', ·) * L) a a' := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The family `1 ⊗ₖ K j` maps a Kronecker product `A ⊗ₖ B` to `A ⊗ₖ ∑ j, K j * B * (K j)ᴴ`. -/
theorem sum_one_kronecker_mul_kronecker_mul_conjTranspose {ι' : Type*} [CommSemiring R]
    [StarRing R] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [Fintype J]
    (K : J → Matrix μ κ R) (A : Matrix ι ι' R) (B : Matrix κ κ R) :
    ∑ j, ((1 : Matrix ι ι R) ⊗ₖ K j) * (A ⊗ₖ B) * ((1 : Matrix ι' ι' R) ⊗ₖ K j)ᴴ =
      A ⊗ₖ ∑ j, K j * B * (K j)ᴴ := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  ext
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Tracing out the first factor turns the map of the family `1 ⊗ₖ K j` into that of the family
`K j`. -/
theorem partialTraceLeft_sum_one_kronecker_mul_mul_conjTranspose [NonAssocSemiring R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J] (K : J → Matrix μ κ R)
    (Y : Matrix (ι × κ) (ι × κ) R) :
    (∑ j, (1 : Matrix ι ι R) ⊗ₖ K j * Y * ((1 : Matrix ι ι R) ⊗ₖ K j)ᴴ).partialTraceLeft =
      ∑ j, K j * Y.partialTraceLeft * (K j)ᴴ := by
  have hY : Y.partialTraceLeft = ∑ i, Y.submatrix (i, ·) (i, ·) := by
    ext
    simp [Matrix.sum_apply]
  have hK (j : J) : ((1 : Matrix ι ι R) ⊗ₖ K j)ᴴ = (1 : Matrix ι ι R) ⊗ₖ (K j)ᴴ := by
    ext ⟨i, a⟩ ⟨i', a'⟩
    obtain rfl | h := eq_or_ne i i'
    · simp
    · simp [h, h.symm]
  ext a a'
  simp only [hK, partialTraceLeft_apply, Matrix.sum_apply,
    one_kronecker_mul_mul_one_kronecker_apply]
  rw [Finset.sum_comm]
  simp only [hY, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]

/-- If `∑ j, (K j)ᴴ * K j = 1`, the map of the family `1 ⊗ₖ K j` does not change the partial trace
over the second factor. -/
theorem partialTraceRight_sum_one_kronecker_mul_mul_conjTranspose [CommSemiring R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [Fintype J]
    {K : J → Matrix μ κ R} (hK : ∑ j, (K j)ᴴ * K j = 1) (Y : Matrix (ι × κ) (ι × κ) R) :
    (∑ j, (1 : Matrix ι ι R) ⊗ₖ K j * Y * ((1 : Matrix ι ι R) ⊗ₖ K j)ᴴ).partialTraceRight =
      Y.partialTraceRight := by
  ext i i'
  -- The `(i, i')` entry is the trace of a block, and the trace is cyclic.
  calc _ = ∑ j, (K j * Y.submatrix (i, ·) (i', ·) * (K j)ᴴ).trace := by
        simp only [conjTranspose_kronecker, conjTranspose_one, partialTraceRight_apply,
          Matrix.sum_apply, one_kronecker_mul_mul_one_kronecker_apply, trace, diag_apply]
        exact Finset.sum_comm
    _ = (Y.submatrix (i, ·) (i', ·)).trace := by
        simp only [trace_mul_cycle (K _), ← trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]
    _ = _ := by simp [trace]

end Matrix
