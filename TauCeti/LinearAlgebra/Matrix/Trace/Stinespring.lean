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

## Main result

* `Matrix.partialTraceRight_rowStack_mul_mul_conjTranspose`: the partial trace of
  `V * X * Vᴴ` is `∑ j, K j * X * (K j)ᴴ`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Section 2.2.
-/

public section

namespace Matrix

variable {R ι κ J : Type*}

/-- Conjugation by `rowStack K` followed by the partial trace over the index of the family
is the map `X ↦ ∑ j, K j * X * (K j)ᴴ`. -/
theorem partialTraceRight_rowStack_mul_mul_conjTranspose [NonUnitalNonAssocSemiring R]
    [Star R] [Fintype ι] [Fintype J] (K : J → Matrix κ ι R) (X : Matrix ι ι R) :
    (rowStack K * X * (rowStack K)ᴴ).partialTraceRight =
      ∑ j, K j * X * (K j)ᴴ := by
  ext k k'
  simp only [partialTraceRight_apply, Matrix.mul_apply, conjTranspose_apply,
    rowStack_apply, Matrix.sum_apply]

end Matrix
