/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
public import TauCeti.Combinatorics.AssociationScheme.PerfectSet

/-!
# Lloyd's theorem for perfect sets in an association scheme

Let `P` and `Q` be the eigenmatrices of an association scheme with classes `0, …, d`, relative to
primitive idempotents `E_0, …, E_d`, and let `a` be the inner distribution of a set `Y` of points.
Lloyd's theorem says that, if `Y` is `I`-perfect, then `∑_(i ∈ I) P_ji = 0` for every `j ≠ 0` with
`(aQ)_j ≠ 0`. It restricts the sets `I` for which a nontrivial `I`-perfect set can exist.

Both results below assume of the class function only that the span of its adjacency matrices
contains a family of primitive idempotents (`TauCeti.IsPrimitiveIdempotents`). Every symmetric
association scheme has such a family (`TauCeti.IsAssocScheme.exists_isPrimitiveIdempotents`).

## Main results

* `TauCeti.IsPrimitiveIdempotents.card_mul_sum_innerDistribution_mul_dualEigenmatrix`:
  `|Y| (aQ)_j = |X| χᵀ E_j χ` for the characteristic vector `χ` of `Y`.
* `TauCeti.IsPerfectSet.sum_eigenmatrix_eq_zero`: Lloyd's theorem.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, Corollary 2.5.4, p. 56.
-/

public section

open Finset Matrix

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} {rel : X → X → Fin (d + 1)}
  {E : Fin (d + 1) → Matrix X X ℝ}

/-- The transform `aQ` of the inner distribution `a` of a set `Y` by the second eigenmatrix `Q`,
as a quadratic form in the characteristic vector `χ` of `Y`: `|Y| (aQ)_j = |X| χᵀ E_j χ`. -/
theorem IsPrimitiveIdempotents.card_mul_sum_innerDistribution_mul_dualEigenmatrix
    (hE : IsPrimitiveIdempotents rel E) (Y : Finset X) (j : Fin (d + 1)) :
    (#Y : ℝ) * ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j =
      Fintype.card X * ((fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ⬝ᵥ
        (E j *ᵥ (fun x ↦ if x ∈ Y then 1 else 0))) := by
  obtain hX | hX := isEmpty_or_nonempty X
  · simp [Y.eq_empty_of_isEmpty]
  -- `E j` is its own projection onto the span of the adjacency matrices.
  have hEj : E j = ∑ i, ((Fintype.card X : ℝ)⁻¹ * dualEigenmatrix rel E i j) • adjMat rel i := by
    rw [← Submodule.starProjection_eq_self_iff.2 (hE.mem_bmAlgebra j),
      starProjection_bmAlgebra_eq_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dualEigenmatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul, div_mul_eq_div_div_swap,
      inv_mul_eq_div]
  conv_rhs => rw [hEj]
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_adjMat_mulVec_indicator, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- **Lloyd's theorem.** If `Y` is an `I`-perfect set with inner distribution `a`, then
`∑_(i ∈ I) P_ji = 0` for every `j ≠ 0` with `(aQ)_j ≠ 0`, where `P` and `Q` are the first and the
second eigenmatrix. The set `I` need not contain `0`. -/
theorem IsPerfectSet.sum_eigenmatrix_eq_zero {I : Finset (Fin (d + 1))} {Y : Finset X}
    (hY : IsPerfectSet rel I Y) (hE : IsPrimitiveIdempotents rel E) {j : Fin (d + 1)}
    (hj : j ≠ 0) (haQ : ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j ≠ 0) :
    ∑ i ∈ I, eigenmatrix rel E j i = 0 := by
  have hmul (i : Fin (d + 1)) : adjMat rel i * E j = eigenmatrix rel E j i • E j := by
    obtain ⟨c, hc⟩ := hE.exists_mul_eq_smul (adjMat_mem_bmAlgebra rel i) j
    rw [eigenmatrix_eq_of_adjMat_mul_eq_smul hE hc, hc]
  -- Multiply `χᵀ ∑_(i ∈ I) A_i = 𝟙ᵀ` by `E j`.
  have hzero := congrArg (· ᵥ* E j) (isPerfectSet_iff_vecMul_sum_adjMat.1 hY)
  simp only [vecMul_vecMul, Finset.sum_mul, hmul, ← Finset.sum_smul, vecMul_smul,
    hE.one_vecMul_eq_zero hj, smul_eq_zero] at hzero
  refine hzero.resolve_right fun hχ ↦ haQ ?_
  -- If `χᵀ E_j = 0`, then `|Y| (aQ)_j = 0`.
  have hcard := hE.card_mul_sum_innerDistribution_mul_dualEigenmatrix Y j
  rw [dotProduct_mulVec, hχ, zero_dotProduct, mul_zero, mul_eq_zero, Nat.cast_eq_zero,
    card_eq_zero] at hcard
  obtain rfl | h := hcard
  · simp
  · exact h

end TauCeti
