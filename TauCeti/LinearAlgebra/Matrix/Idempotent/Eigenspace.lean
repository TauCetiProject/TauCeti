/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Eigenspace.Idempotents
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Eigenspaces of combinations of complete orthogonal idempotent matrices

Let `E` be a finite complete orthogonal family of idempotent matrices: `E i * E j = 0` for
`i ≠ j` and `∑ i, E i = 1`. The matrix `∑ i, c i • E i` acts on the column space of each `E i` as
the scalar `c i`. Transporting the corresponding results for endomorphisms in
`TauCeti/LinearAlgebra/Eigenspace/Idempotents.lean` along `Matrix.mulVecLin`, its eigenspace at `μ`
has dimension `∑ i with c i = μ, rank (E i)`, and its characteristic polynomial is
`∏ i, (X - c i) ^ rank (E i)`.

## Main results

* `CompleteOrthogonalIdempotents.finrank_eigenspace_mulVecLin_sum_smul`: over a field, the
  eigenspace of `∑ i, c i • E i` at `μ` has dimension `∑ i with c i = μ, rank (E i)`.
* `CompleteOrthogonalIdempotents.matrixCharpoly_sum_smul`: over a commutative ring, if the column
  spaces of the `E i` are free (as they always are over a field), the characteristic polynomial of
  `∑ i, c i • E i` is `∏ i, (X - c i) ^ rank (E i)`.
-/

public section

open Module Matrix

namespace CompleteOrthogonalIdempotents

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Eigenspaces of an idempotent decomposition.** For a complete orthogonal family of
idempotent matrices `E`, the eigenspace of `∑ i, c i • E i` at `μ` has dimension
`∑ i with c i = μ, rank (E i)`. -/
theorem finrank_eigenspace_mulVecLin_sum_smul {K : Type*} [Field K] [DecidableEq K]
    {E : ι → Matrix n n K} (hE : CompleteOrthogonalIdempotents E) (c : ι → K) (μ : K) :
    finrank K (End.eigenspace (∑ i, c i • E i).mulVecLin μ) = ∑ i with c i = μ, (E i).rank := by
  let φ := (toLinAlgEquiv' : Matrix n n K ≃ₐ[K] End K (n → K))
  have hφ (A : Matrix n n K) : φ A = A.mulVecLin :=
    LinearMap.ext fun v ↦ (toLinAlgEquiv'_apply A v).trans (mulVecLin_apply A v).symm
  have h := hE.mulVecLin.eigenspace_sum_smul c μ
  simp only [← hφ, ← map_smul, ← map_sum] at h
  rw [← hφ, h, hφ, finrank_range_mulVecLin,
    OrthogonalIdempotents.rank_sum hE.toOrthogonalIdempotents]

open Polynomial in
/-- **The characteristic polynomial of an idempotent decomposition.** For a complete orthogonal
family of idempotent matrices `E` over a commutative ring whose column spaces are free, the
characteristic polynomial of `∑ i, c i • E i` is `∏ i, (X - c i) ^ rank (E i)`. The scalars `c i`
need not be distinct. Over a field the freeness hypothesis is found by instance search. -/
theorem matrixCharpoly_sum_smul {R : Type*} [CommRing R] {E : ι → Matrix n n R}
    [∀ i, Module.Free R (LinearMap.range (E i).mulVecLin)]
    (hE : CompleteOrthogonalIdempotents E) (c : ι → R) :
    (∑ i, c i • E i).charpoly = ∏ i, (X - C (c i)) ^ (E i).rank := by
  have hlin : (∑ i, c i • E i).mulVecLin = ∑ i, c i • (E i).mulVecLin := by
    simp only [map_sum, map_smul]
  rw [← charpoly_mulVecLin, hlin, hE.mulVecLin.charpoly_sum_smul]
  simp only [finrank_range_mulVecLin]

end CompleteOrthogonalIdempotents
