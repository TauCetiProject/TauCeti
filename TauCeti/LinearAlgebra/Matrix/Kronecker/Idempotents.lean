/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Idempotents

/-!
# Kronecker products of complete orthogonal idempotents

If `e : ι → Matrix m m R` and `f : κ → Matrix n n R` are complete families of orthogonal
idempotents over a commutative ring, so are the Kronecker products `e i ⊗ₖ f j`, indexed by
`ι × κ`. Idempotence and orthogonality follow from the mixed-product rule
`(A * B) ⊗ₖ (A' * B') = (A ⊗ₖ A') * (B ⊗ₖ B')` (`Matrix.mul_kronecker_mul`), and completeness
from the bilinearity of `⊗ₖ` and `1 ⊗ₖ 1 = 1`.

This is how spectral decompositions combine under Kronecker products: if `M = ∑ i, θ i • e i` and
`N = ∑ j, φ j • f j`, then `M ⊗ₖ N = ∑ (i, j), (θ i * φ j) • (e i ⊗ₖ f j)`, so the eigenvalues of
`M ⊗ₖ N` are the products `θ i * φ j` on the ranges of the `e i ⊗ₖ f j`. It is used for the
adjacency spectra of graphs whose adjacency matrix is a Kronecker product, such as the complete
equipartite graphs.

## Main results

* `CompleteOrthogonalIdempotents.kronecker`: the Kronecker products of two complete orthogonal
  families of idempotent matrices form a complete orthogonal family.
-/

public section

open Matrix
open scoped Kronecker

variable {R ι κ m n : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The Kronecker products `e i ⊗ₖ f j` of two complete orthogonal families of idempotent matrices
form a complete orthogonal family of idempotent matrices indexed by `ι × κ`. -/
theorem CompleteOrthogonalIdempotents.kronecker {e : ι → Matrix m m R} {f : κ → Matrix n n R}
    (he : CompleteOrthogonalIdempotents e) (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents fun p : ι × κ ↦ e p.1 ⊗ₖ f p.2 where
  idem p := by
    rw [IsIdempotentElem, ← mul_kronecker_mul, (he.idem p.1).eq, (hf.idem p.2).eq]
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
