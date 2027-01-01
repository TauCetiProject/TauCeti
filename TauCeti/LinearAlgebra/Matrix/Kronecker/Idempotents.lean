/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.Defs

import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Kronecker products of complete orthogonal idempotents

If `e : ι → Matrix m m R` and `f : κ → Matrix n n R` are complete families of orthogonal
idempotents over a commutative semiring, so are the Kronecker products `e i ⊗ₖ f j`, indexed by
`ι × κ`. Idempotence and orthogonality follow from the mixed-product rule
`(A * B) ⊗ₖ (A' * B') = (A ⊗ₖ A') * (B ⊗ₖ B')` (`Matrix.mul_kronecker_mul`), and completeness
from the bilinearity of `⊗ₖ` and `1 ⊗ₖ 1 = 1`. Over a local ring of characteristic zero, such as a
field of characteristic zero, the rank of a Kronecker product of idempotents is the product of the
ranks, because the rank of an idempotent matrix is its trace and the trace is multiplicative.

This is how spectral decompositions combine under Kronecker products: if `M = ∑ i, θ i • e i` and
`N = ∑ j, φ j • f j`, then `M ⊗ₖ N = ∑ (i, j), (θ i * φ j) • (e i ⊗ₖ f j)`, so the eigenvalues of
`M ⊗ₖ N` are the products `θ i * φ j` on the ranges of the `e i ⊗ₖ f j`. It is used for the
adjacency spectra of graphs whose adjacency matrix is a Kronecker product, such as the complete
equipartite graphs.

## Main results

* `IsIdempotentElem.kronecker`: the Kronecker product of two idempotent matrices is idempotent.
* `CompleteOrthogonalIdempotents.kronecker`: the Kronecker products of two complete orthogonal
  families of idempotent matrices form a complete orthogonal family.
* `Matrix.IsIdempotentElem.rank_kronecker`: the rank of a Kronecker product of idempotent
  matrices is the product of the ranks.
-/

public section

open Matrix
open scoped Kronecker

variable {R ι κ m n : Type*} [CommSemiring R] [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]

/-- The Kronecker product of two idempotent matrices is idempotent. -/
theorem IsIdempotentElem.kronecker {A : Type*} [NonUnitalCommSemiring A] {e : Matrix m m A}
    {f : Matrix n n A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    IsIdempotentElem (e ⊗ₖ f) := by
  rw [IsIdempotentElem]
  ext ⟨i, j⟩ ⟨k, l⟩
  -- `Matrix.mul_kronecker_mul` is stated for unital semirings only.
  simp_rw [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, mul_mul_mul_comm,
    ← Finset.sum_mul_sum, ← Matrix.mul_apply, he.eq, hf.eq]

/-- The Kronecker products `e i ⊗ₖ f j` of two complete orthogonal families of idempotent matrices
form a complete orthogonal family of idempotent matrices indexed by `ι × κ`. -/
theorem CompleteOrthogonalIdempotents.kronecker [DecidableEq m] [DecidableEq n]
    {e : ι → Matrix m m R} {f : κ → Matrix n n R}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun p : ι × κ ↦ e p.1 ⊗ₖ f p.2 where
  idem p := (he.idem p.1).kronecker (hf.idem p.2)
  ortho p q hpq := by
    dsimp only
    rw [← mul_kronecker_mul]
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    by_cases hi : i = i'
    · rw [hf.ortho fun hj ↦ hpq (Prod.ext hi hj), kronecker_zero]
    · rw [he.ortho hi, zero_kronecker]
  complete := by
    rw [Fintype.sum_prod_type, ← one_kronecker_one, ← he.complete, ← hf.complete]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm

/-- Over a local ring of characteristic zero, the rank of a Kronecker product of idempotent
matrices is the product of their ranks. -/
theorem Matrix.IsIdempotentElem.rank_kronecker {A : Type*} [CommRing A] [IsLocalRing A]
    [CharZero A] {X : Matrix m m A} {Y : Matrix n n A} (hX : IsIdempotentElem X)
    (hY : IsIdempotentElem Y) : (X ⊗ₖ Y).rank = X.rank * Y.rank := by
  classical
  refine IsIdempotentElem.rank_eq_of_trace_eq ?_ ?_
  · rw [IsIdempotentElem, ← mul_kronecker_mul, hX.eq, hY.eq]
  · rw [trace_kronecker, hX.trace_eq_rank, hY.trace_eq_rank, Nat.cast_mul]
