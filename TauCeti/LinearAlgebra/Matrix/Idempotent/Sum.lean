/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Algebra.Star.Projection.Family
import TauCeti.LinearAlgebra.End.Cochran
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrices with an idempotent sum

Let `B : κ → Matrix ι ι K` be a finite family of square matrices whose sum `∑ i, B i` is
idempotent. This file compares three conditions on the family: every `B i` is idempotent; the
`B i` are orthogonal idempotents (Mathlib's `OrthogonalIdempotents`: idempotent, with
`B i * B j = 0` for `i ≠ j`); the rank of the sum is the sum of the ranks.

The family `B` together with `1 - ∑ i, B i`, indexed by `Option κ`, sums to `1`, and
`rank (1 - ∑ i, B i) + rank (∑ i, B i)` is the size of the matrices. So the rank criteria of the
algebraic form of Cochran's theorem
(`Module.End.completeOrthogonalIdempotents_of_sum_finrank_range_le` and
`Module.End.sum_finrank_range_eq_finrank_of_isIdempotentElem`), applied to the endomorphisms
`Matrix.toLinAlgEquiv' (B i)` of `ι → K`, give the equivalence. The implication from orthogonal
idempotents to the additivity of the ranks is `Matrix.OrthogonalIdempotents.rank_sum`.

## Main results

* `Matrix.orthogonalIdempotents_of_sum_rank_le_rank_sum`: over a field, if `∑ i, B i` is
  idempotent and `∑ i, rank (B i) ≤ rank (∑ i, B i)`, then the `B i` are orthogonal
  idempotents.
* `Matrix.tfae_orthogonalIdempotents_of_isIdempotentElem_sum`: the generalized idempotent
  theorem. Over a field of characteristic zero, if `∑ i, B i` is idempotent, then the three
  conditions above are equivalent.
* `Matrix.orthogonalIdempotents_of_isIdempotentElem_sum`: Hermitian matrices over a star-ordered
  ring with a proper star (for example real symmetric matrices) with an idempotent sum and with
  `B i * B j = 0` for `i ≠ j` are orthogonal idempotents. This is the matrix case of
  `orthogonalIdempotents_of_isIdempotentElem_sum` for self-adjoint elements of a star ring.

## References

* G. P. H. Styan, *Notes on the distribution of quadratic forms in singular normal variables*,
  Technical Report 122, School of Statistics, University of Minnesota, 1969 (University of
  Minnesota Digital Conservancy).
-/

public section

open Module LinearMap

namespace Matrix

variable {K ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

section Field

variable [Field K]

/-- The endomorphisms given by `1 - ∑ i, B i` and by the `B i` sum to `1`. -/
private lemma sum_toLinAlgEquiv'_option_elim (B : κ → Matrix ι ι K) :
    ∑ o, toLinAlgEquiv' (Option.elim o (1 - ∑ i, B i) B) = (1 : Module.End K (ι → K)) := by
  rw [← map_sum, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, sub_add_cancel, map_one]

/-- The ranks of the endomorphisms given by `1 - ∑ i, B i` and by the `B i` add up to
`rank (1 - ∑ i, B i) + ∑ i, rank (B i)`. -/
private lemma sum_finrank_range_toLinAlgEquiv'_option_elim (B : κ → Matrix ι ι K) :
    ∑ o, finrank K (range (toLinAlgEquiv' (Option.elim o (1 - ∑ i, B i) B))) =
      (1 - ∑ i, B i).rank + ∑ i, (B i).rank := by
  rw [Fintype.sum_option]
  -- `toLinAlgEquiv' M` is `M.mulVecLin` by definition
  exact congrArg₂ (· + ·) (finrank_range_mulVecLin (1 - ∑ i, B i))
    (Finset.sum_congr rfl fun i _ ↦ finrank_range_mulVecLin (B i))

/-- Over a field, square matrices `B i` with an idempotent sum and with
`∑ i, rank (B i) ≤ rank (∑ i, B i)` are orthogonal idempotents. -/
theorem orthogonalIdempotents_of_sum_rank_le_rank_sum {B : κ → Matrix ι ι K}
    (hB : IsIdempotentElem (∑ i, B i)) (h : ∑ i, (B i).rank ≤ (∑ i, B i).rank) :
    OrthogonalIdempotents B := by
  have hcard := IsIdempotentElem.rank_one_sub_add_rank hB
  have hC := Module.End.completeOrthogonalIdempotents_of_sum_finrank_range_le
    (sum_toLinAlgEquiv'_option_elim B) (by
      rw [sum_finrank_range_toLinAlgEquiv'_option_elim, Module.finrank_fintype_fun_eq_card]
      omega)
  refine ⟨fun i ↦ toLinAlgEquiv'.injective ?_, fun i j hij ↦ toLinAlgEquiv'.injective ?_⟩
  · rw [map_mul]
    exact (hC.idem (some i)).eq
  · rw [map_mul, map_zero]
    exact hC.ortho ((Option.some_injective κ).ne hij)

/-- **The generalized idempotent theorem.** Over a field of characteristic zero, let the square
matrices `B i` have an idempotent sum. Then the following are equivalent: every `B i` is
idempotent; the `B i` are orthogonal idempotents; `rank (∑ i, B i) = ∑ i, rank (B i)`. -/
theorem tfae_orthogonalIdempotents_of_isIdempotentElem_sum [CharZero K]
    (B : κ → Matrix ι ι K) (hB : IsIdempotentElem (∑ i, B i)) :
    List.TFAE [∀ i, IsIdempotentElem (B i), OrthogonalIdempotents B,
      (∑ i, B i).rank = ∑ i, (B i).rank] := by
  tfae_have 1 → 2 := fun h ↦ by
    have hidem (o : Option κ) : IsIdempotentElem (Option.elim o (1 - ∑ i, B i) B) :=
      o.rec hB.one_sub h
    have hsum := Module.End.sum_finrank_range_eq_finrank_of_isIdempotentElem
      (sum_toLinAlgEquiv'_option_elim B) fun o ↦ (hidem o).map toLinAlgEquiv'
    rw [sum_finrank_range_toLinAlgEquiv'_option_elim, Module.finrank_fintype_fun_eq_card] at hsum
    have hcard := IsIdempotentElem.rank_one_sub_add_rank hB
    exact orthogonalIdempotents_of_sum_rank_le_rank_sum hB (by omega)
  tfae_have 2 → 3 := fun h ↦ OrthogonalIdempotents.rank_sum h Finset.univ
  tfae_have 3 → 2 := fun h ↦ orthogonalIdempotents_of_sum_rank_le_rank_sum hB h.ge
  tfae_have 2 → 1 := fun h ↦ h.idem
  tfae_finish

end Field

section StarOrderedRing

variable {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R]

/-- Hermitian square matrices `B i` over a star-ordered ring with a proper star, with an
idempotent sum and with `B i * B j = 0` for `i ≠ j`, are orthogonal idempotents. Over `ℝ` these
are real symmetric matrices. -/
theorem orthogonalIdempotents_of_isIdempotentElem_sum (B : κ → Matrix ι ι R)
    (hBh : ∀ i, (B i).IsHermitian) (hB : IsIdempotentElem (∑ i, B i))
    (hBB : Pairwise fun i j ↦ B i * B j = 0) :
    OrthogonalIdempotents B :=
  _root_.orthogonalIdempotents_of_isIdempotentElem_sum (fun i ↦ (hBh i).isSelfAdjoint) hB hBB

end StarOrderedRing

end Matrix
