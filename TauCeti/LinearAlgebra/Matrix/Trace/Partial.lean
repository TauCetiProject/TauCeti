/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The partial trace of a matrix on a product index

For a square matrix `Y` with rows and columns indexed by `m × n`, the *partial trace over the
second factor* is the `m × m` matrix `Matrix.partialTraceRight Y` with entries
`∑ k, Y (i, k) (j, k)`, the sum of the diagonal blocks `Matrix.blockDiag Y k`. When the index
`m × n` labels the monomial basis of a tensor product of two finite-dimensional spaces, this is
the partial trace `Tr₂` of quantum mechanics, which forgets the second subsystem.

The partial trace preserves the trace, `Matrix.trace_partialTraceRight`, sends a Kronecker product
`A ⊗ₖ B` to `Tr B • A`, `Matrix.partialTraceRight_kronecker`, sends `1` to `card n • 1`,
`Matrix.partialTraceRight_one`, sends a matrix unit `single (i, k) (j, l) a` to
`if k = l then single i j a else 0`, `Matrix.partialTraceRight_single`, sends a block-diagonal
matrix to the sum of its blocks,
`Matrix.partialTraceRight_blockDiagonal`, and is a bimodule map over the first factor:
`Tr₂ ((A ⊗ₖ 1) * Y * (B ⊗ₖ 1)) = A * Tr₂ Y * B`
(`Matrix.partialTraceRight_kronecker_one_mul`, `Matrix.partialTraceRight_mul_kronecker_one`). It
commutes with conjugate transposition and preserves positive semidefiniteness, since each
diagonal block is a compression of `Y`.

Symmetrically, the *partial trace over the first factor* is the `n × n` matrix
`Matrix.partialTraceLeft Y` with entries `∑ k, Y (k, i) (k, j)`, the partial trace `Tr₁` that
forgets the first subsystem. It has the mirror-image properties: it preserves the trace and
positive semidefiniteness, sends `A ⊗ₖ B` to `Tr A • B`, sends a matrix unit
`single (i, k) (j, l) a` to `if i = j then single k l a else 0`
(`Matrix.partialTraceLeft_single`), and is a bimodule map over the second
factor, `Tr₁ ((1 ⊗ₖ A) * Y * (1 ⊗ₖ B)) = A * Tr₁ Y * B`. Together, `Tr₂ ρ` and `Tr₁ ρ` are the two
reduced density matrices of a state `ρ` of a bipartite system. Over a nonempty traced factor both
partial traces also preserve positive definiteness.

Swapping the two factors by `Equiv.prodComm` exchanges the two partial traces. On a tripartite
system indexed by `(m × n) × o`, regrouped to `m × (n × o)` by `Equiv.prodAssoc`, the partial traces
over the first and third factors commute, the reductions to the first and to the third factor do
not depend on the grouping, and tracing out the third factor of `A ⊗ₖ Y` traces out the second
factor of `Y`.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R m n : Type*} [Fintype n]

section AddCommMonoid

variable [AddCommMonoid R]

/-- The **partial trace** over the second factor of a square matrix indexed by `m × n`: the
`m × m` matrix with entries `∑ k, Y (i, k) (j, k)`, the sum of the diagonal blocks of `Y`. -/
def partialTraceRight (Y : Matrix (m × n) (m × n) R) : Matrix m m R :=
  ∑ k, blockDiag Y k

@[simp]
theorem partialTraceRight_apply (Y : Matrix (m × n) (m × n) R) (i j : m) :
    partialTraceRight Y i j = ∑ k, Y (i, k) (j, k) := by
  simp [partialTraceRight, Matrix.sum_apply, blockDiag_apply]

@[simp]
theorem partialTraceRight_zero : partialTraceRight (0 : Matrix (m × n) (m × n) R) = 0 := by
  ext
  simp

@[simp]
theorem partialTraceRight_add (Y Z : Matrix (m × n) (m × n) R) :
    partialTraceRight (Y + Z) = partialTraceRight Y + partialTraceRight Z := by
  ext
  simp [Finset.sum_add_distrib]

@[simp]
theorem partialTraceRight_smul {α : Type*} [DistribSMul α R] (c : α)
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (c • Y) = c • partialTraceRight Y := by
  ext
  simp [Finset.smul_sum]

/-- The partial trace preserves the trace. -/
@[simp]
theorem trace_partialTraceRight [Fintype m] (Y : Matrix (m × n) (m × n) R) :
    trace (partialTraceRight Y) = trace Y := by
  simp [trace, Fintype.sum_prod_type]

/-- The partial trace commutes with conjugate transposition. -/
@[simp]
theorem partialTraceRight_conjTranspose [StarAddMonoid R] (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight Yᴴ = (partialTraceRight Y)ᴴ := by
  ext
  simp [star_sum]

/-- The partial trace of a block-diagonal matrix is the sum of its blocks. -/
@[simp]
theorem partialTraceRight_blockDiagonal [DecidableEq n] (M : n → Matrix m m R) :
    partialTraceRight (blockDiagonal M) = ∑ k, M k := by
  simp [partialTraceRight]

/-- The partial trace of a matrix unit `single (i, k) (j, l) a` over the second factor is
`single i j a` when `k = l`, and `0` otherwise. -/
@[simp]
theorem partialTraceRight_single [DecidableEq m] [DecidableEq n] (i j : m) (k l : n) (a : R) :
    partialTraceRight (single (i, k) (j, l) a) = if k = l then single i j a else 0 := by
  have hcomp (Y : Matrix (m × n) (m × n) R) :
      partialTraceRight Y = ((comp m m n n R).symm Y).map (traceAddMonoidHom n R) := by
    ext r s
    simp [partialTraceRight_apply, trace, diag_apply]
  rw [hcomp, comp_symm_single, map_single]
  by_cases hkl : k = l
  · subst hkl
    simp [traceAddMonoidHom]
  · simp [traceAddMonoidHom, hkl, trace_single_eq_of_ne]

end AddCommMonoid

section Semiring

/-- The partial trace of a Kronecker product `A ⊗ₖ B` is `Tr B • A`. -/
@[simp]
theorem partialTraceRight_kronecker [CommSemiring R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTraceRight (A ⊗ₖ B) = trace B • A := by
  ext
  simp [trace, Finset.sum_mul, mul_comm (A _ _)]

/-- The partial trace of the identity is `card n • 1`. -/
@[simp]
theorem partialTraceRight_one [NonAssocSemiring R] [DecidableEq m] [DecidableEq n] :
    partialTraceRight (1 : Matrix (m × n) (m × n) R) = (Fintype.card n : R) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

variable [Semiring R] [Fintype m] [DecidableEq n]

/-- The partial trace is left linear over the first factor:
`Tr₂ ((A ⊗ₖ 1) * Y) = A * Tr₂ Y`. -/
theorem partialTraceRight_kronecker_one_mul (A : Matrix m m R) (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight ((A ⊗ₖ (1 : Matrix n n R)) * Y) = A * partialTraceRight Y := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.one_apply, Finset.mul_sum]

/-- The partial trace is right linear over the first factor:
`Tr₂ (Y * (B ⊗ₖ 1)) = Tr₂ Y * B`. -/
theorem partialTraceRight_mul_kronecker_one (Y : Matrix (m × n) (m × n) R) (B : Matrix m m R) :
    partialTraceRight (Y * (B ⊗ₖ (1 : Matrix n n R))) = partialTraceRight Y * B := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.one_apply, Finset.sum_mul]

end Semiring

/-- The partial trace of a positive semidefinite matrix is positive semidefinite: it is the sum of
the compressions of `Y` to the diagonal blocks. -/
theorem PosSemidef.partialTraceRight [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosSemidef) :
    Y.partialTraceRight.PosSemidef := by
  have hblock (k : n) : blockDiag Y k = Y.submatrix (·, k) (·, k) := by
    ext
    simp [blockDiag_apply]
  exact posSemidef_sum _ fun k _ => hblock k ▸ hY.submatrix _

/-- The partial trace over a nonempty second factor of a positive definite matrix is positive
definite. -/
theorem PosDef.partialTraceRight [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Nonempty n] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosDef) :
    Y.partialTraceRight.PosDef := by
  classical
  obtain ⟨k⟩ := ‹Nonempty n›
  have hsum : Y.partialTraceRight = ∑ k, Y.submatrix (·, k) (·, k) := by
    ext
    simp [Matrix.sum_apply]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact (hY.submatrix fun _ _ h ↦ (Prod.ext_iff.1 h).1).add_posSemidef
    (posSemidef_sum _ fun _ _ ↦ hY.posSemidef.submatrix _)

section Left

omit [Fintype n]

variable [Fintype m]

section AddCommMonoid

variable [AddCommMonoid R]

/-- The **partial trace** over the first factor of a square matrix indexed by `m × n`: the
`n × n` matrix with entries `∑ k, Y (k, i) (k, j)`, the sum of the compressions of `Y` to the
blocks `{k} × n`. -/
def partialTraceLeft (Y : Matrix (m × n) (m × n) R) : Matrix n n R :=
  ∑ k, Y.submatrix (k, ·) (k, ·)

@[simp]
theorem partialTraceLeft_apply (Y : Matrix (m × n) (m × n) R) (i j : n) :
    partialTraceLeft Y i j = ∑ k, Y (k, i) (k, j) := by
  simp [partialTraceLeft, Matrix.sum_apply]

@[simp]
theorem partialTraceLeft_zero : partialTraceLeft (0 : Matrix (m × n) (m × n) R) = 0 := by
  ext
  simp

@[simp]
theorem partialTraceLeft_add (Y Z : Matrix (m × n) (m × n) R) :
    partialTraceLeft (Y + Z) = partialTraceLeft Y + partialTraceLeft Z := by
  ext
  simp [Finset.sum_add_distrib]

@[simp]
theorem partialTraceLeft_smul {α : Type*} [DistribSMul α R] (c : α)
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (c • Y) = c • partialTraceLeft Y := by
  ext
  simp [Finset.smul_sum]

/-- The partial trace over the first factor preserves the trace. -/
@[simp]
theorem trace_partialTraceLeft [Fintype n] (Y : Matrix (m × n) (m × n) R) :
    trace (partialTraceLeft Y) = trace Y := by
  simp [trace, Fintype.sum_prod_type, Finset.sum_comm (γ := n)]

/-- The partial trace over the first factor commutes with conjugate transposition. -/
@[simp]
theorem partialTraceLeft_conjTranspose [StarAddMonoid R] (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft Yᴴ = (partialTraceLeft Y)ᴴ := by
  ext
  simp [star_sum]

end AddCommMonoid

section Semiring

/-- The partial trace over the first factor of a Kronecker product `A ⊗ₖ B` is `Tr A • B`. -/
@[simp]
theorem partialTraceLeft_kronecker [Semiring R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTraceLeft (A ⊗ₖ B) = trace A • B := by
  ext
  simp [trace, Finset.sum_mul]

/-- The partial trace over the first factor of the identity is `card m • 1`. -/
@[simp]
theorem partialTraceLeft_one [NonAssocSemiring R] [DecidableEq m] [DecidableEq n] :
    partialTraceLeft (1 : Matrix (m × n) (m × n) R) = (Fintype.card m : R) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

variable [Semiring R] [Fintype n] [DecidableEq m]

/-- The partial trace over the first factor is left linear over the second factor:
`Tr₁ ((1 ⊗ₖ A) * Y) = A * Tr₁ Y`. -/
theorem partialTraceLeft_one_kronecker_mul (A : Matrix n n R) (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (((1 : Matrix m m R) ⊗ₖ A) * Y) = A * partialTraceLeft Y := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [Matrix.one_apply, Finset.mul_sum] using Finset.sum_comm (β := R)

/-- The partial trace over the first factor is right linear over the second factor:
`Tr₁ (Y * (1 ⊗ₖ B)) = Tr₁ Y * B`. -/
theorem partialTraceLeft_mul_one_kronecker (Y : Matrix (m × n) (m × n) R) (B : Matrix n n R) :
    partialTraceLeft (Y * ((1 : Matrix m m R) ⊗ₖ B)) = partialTraceLeft Y * B := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [Matrix.one_apply, Finset.sum_mul] using Finset.sum_comm (β := R)

end Semiring

/-- The partial trace over the first factor of a positive semidefinite matrix is positive
semidefinite: it is the sum of the compressions of `Y` to the blocks `{k} × n`. -/
theorem PosSemidef.partialTraceLeft [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosSemidef) :
    Y.partialTraceLeft.PosSemidef :=
  posSemidef_sum _ fun _ _ => hY.submatrix _

/-- The partial trace over a nonempty first factor of a positive definite matrix is positive
definite. -/
theorem PosDef.partialTraceLeft [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Nonempty m] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosDef) :
    Y.partialTraceLeft.PosDef := by
  classical
  obtain ⟨k⟩ := ‹Nonempty m›
  rw [Matrix.partialTraceLeft, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact (hY.submatrix fun _ _ h ↦ (Prod.ext_iff.1 h).2).add_posSemidef
    (posSemidef_sum _ fun _ _ ↦ hY.posSemidef.submatrix _)

end Left

section Comm

variable [AddCommMonoid R]

omit [Fintype n] in
/-- Tracing out the second factor after swapping the two factors traces out the first one. -/
theorem partialTraceRight_reindex_prodComm [Fintype m] (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (reindex (Equiv.prodComm m n) (Equiv.prodComm m n) Y) =
      Y.partialTraceLeft := by
  ext
  simp

omit [Fintype n] in
/-- The partial trace of a matrix unit `single (i, k) (j, l) a` over the first factor is
`single k l a` when `i = j`, and `0` otherwise. -/
@[simp]
theorem partialTraceLeft_single [Fintype m] [DecidableEq m] [DecidableEq n]
    (i j : m) (k l : n) (a : R) :
    partialTraceLeft (single (i, k) (j, l) a) = if i = j then single k l a else 0 := by
  rw [← partialTraceRight_reindex_prodComm, reindex_apply, submatrix_single_equiv,
    Equiv.symm_symm, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Prod.swap_prod_mk, partialTraceRight_single]

/-- Tracing out the first factor after swapping the two factors traces out the second one. -/
theorem partialTraceLeft_reindex_prodComm (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (reindex (Equiv.prodComm m n) (Equiv.prodComm m n) Y) =
      Y.partialTraceRight := by
  ext
  simp

end Comm

section Assoc

variable {o : Type*} [Fintype m] [Fintype o]

omit [Fintype n] [Fintype m] in
/-- On a tripartite system, tracing out the third factor of `A ⊗ₖ Y`, regrouped from
`m × (n × o)` to `(m × n) × o`, traces out the second factor of `Y`. -/
theorem partialTraceRight_reindex_prodAssoc_symm_kronecker [NonUnitalNonAssocSemiring R]
    (A : Matrix m m R) (Y : Matrix (n × o) (n × o) R) :
    partialTraceRight
        (reindex (Equiv.prodAssoc m n o).symm (Equiv.prodAssoc m n o).symm (A ⊗ₖ Y)) =
      A ⊗ₖ Y.partialTraceRight := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Finset.mul_sum]

omit [Fintype n] in
/-- On a tripartite system indexed by `(m × n) × o`, tracing out the third and then the first
factor gives the same reduced matrix of the middle factor as tracing out the first factor, after
regrouping to `m × (n × o)`, and then the third. -/
theorem partialTraceRight_partialTraceLeft_reindex_prodAssoc [AddCommMonoid R]
    (Y : Matrix ((m × n) × o) ((m × n) × o) R) :
    partialTraceRight
        (reindex (Equiv.prodAssoc m n o) (Equiv.prodAssoc m n o) Y).partialTraceLeft =
      Y.partialTraceRight.partialTraceLeft := by
  ext j j'
  simpa using Finset.sum_comm

omit [Fintype m] in
/-- On a tripartite system indexed by `(m × n) × o`, tracing out the last two factors at once, after
regrouping to `m × (n × o)`, is the same as tracing out the third and then the second factor. -/
theorem partialTraceRight_reindex_prodAssoc [AddCommMonoid R]
    (Y : Matrix ((m × n) × o) ((m × n) × o) R) :
    partialTraceRight (reindex (Equiv.prodAssoc m n o) (Equiv.prodAssoc m n o) Y) =
      Y.partialTraceRight.partialTraceRight := by
  ext
  simp [Fintype.sum_prod_type]

omit [Fintype o] in
/-- On a tripartite system indexed by `(m × n) × o`, tracing out the first and then the second
factor, after regrouping to `m × (n × o)`, is the same as tracing out the first two factors at
once. -/
theorem partialTraceLeft_partialTraceLeft_reindex_prodAssoc [AddCommMonoid R]
    (Y : Matrix ((m × n) × o) ((m × n) × o) R) :
    partialTraceLeft
        (reindex (Equiv.prodAssoc m n o) (Equiv.prodAssoc m n o) Y).partialTraceLeft =
      Y.partialTraceLeft := by
  ext
  simpa [Fintype.sum_prod_type] using Finset.sum_comm

end Assoc

end Matrix
