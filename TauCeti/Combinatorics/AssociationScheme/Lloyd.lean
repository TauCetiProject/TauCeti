/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.PerfectSet

/-!
# Lloyd's theorem for perfect sets in an association scheme

Let `P` and `Q` be the eigenmatrices of an association scheme with classes `0, …, d`, relative to
primitive idempotents `E_0, …, E_d`, and let `a` be the inner distribution of a set `Y` of points.
Lloyd's theorem says that, if `Y` is `I`-perfect, then `∑_(i ∈ I) P_ji = 0` for every `j ≠ 0` with
`(aQ)_j ≠ 0`. It restricts the sets `I` for which a nontrivial `I`-perfect set can exist.

The theorem assumes of the class function only that the span of its adjacency matrices
contains a family of primitive idempotents (`TauCeti.IsPrimitiveIdempotents`). Every symmetric
association scheme has such a family (`TauCeti.IsAssocScheme.exists_isPrimitiveIdempotents`).

## Main results

* `TauCeti.IsPerfectSet.sum_eigenmatrix_eq_zero`: Lloyd's theorem.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, Corollary 2.5.4, p. 56.
-/

public section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} {rel : X → X → Fin (d + 1)}
  {E : Fin (d + 1) → Matrix X X ℝ}

/-- **Lloyd's theorem.** If `Y` is an `I`-perfect set with inner distribution `a`, then
`∑_(i ∈ I) P_ji = 0` for every `j ≠ 0` with `(aQ)_j ≠ 0`, where `P` and `Q` are the first and the
second eigenmatrix. The set `I` need not contain `0`. -/
theorem IsPerfectSet.sum_eigenmatrix_eq_zero {I : Finset (Fin (d + 1))} {Y : Finset X}
    (hY : IsPerfectSet rel I Y) (hE : IsPrimitiveIdempotents rel E) {j : Fin (d + 1)}
    (hj : j ≠ 0) (haQ : ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j ≠ 0) :
    ∑ i ∈ I, eigenmatrix rel E j i = 0 := by
  -- Multiply `χᵀ ∑_(i ∈ I) A_i = 𝟙ᵀ` by `E j`.
  have hzero := congrArg (· ᵥ* E j) (isPerfectSet_iff_vecMul_sum_adjMat.1 hY)
  simp only [vecMul_vecMul, Finset.sum_mul, adjMat_mul_eq_eigenmatrix_smul hE,
    ← Finset.sum_smul, vecMul_smul,
    hE.one_vecMul_eq_zero hj, smul_eq_zero] at hzero
  refine hzero.resolve_right fun hχ ↦ haQ ?_
  -- If `χᵀ E_j = 0`, then `|Y| (aQ)_j = 0`.
  have hcard := card_mul_sum_innerDistribution_mul_dualEigenmatrix Y j (hE.mem_bmAlgebra j)
  rw [dotProduct_mulVec, hχ, zero_dotProduct, mul_zero, mul_eq_zero, Nat.cast_eq_zero,
    card_eq_zero] at hcard
  obtain rfl | h := hcard
  · simp
  · exact h

end TauCeti
