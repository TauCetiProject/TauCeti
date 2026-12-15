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
import TauCeti.LinearAlgebra.End.Cochran
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrices with an idempotent sum

Let `B : κ → Matrix ι ι K` be a finite family of square matrices whose sum `∑ i, B i` is
idempotent. This file compares three conditions on the family: every `B i` is idempotent; the
`B i` are orthogonal idempotents (Mathlib's `OrthogonalIdempotents`: idempotent, with
`B i * B j = 0` for `i ≠ j`); the rank of the sum is the sum of the ranks.

The family `B` together with `1 - ∑ i, B i`, indexed by `Option κ`, sums to `1`, and
`rank (1 - ∑ i, B i) + rank (∑ i, B i)` is the size of the matrices. So the algebraic form of
Cochran's theorem (`Module.End.tfae_isIdempotentElem_of_sum_eq_one`), applied to the
endomorphisms `Matrix.toLinAlgEquiv' (B i)` of `ι → K`, gives the equivalence. The implication
from orthogonal idempotents to the additivity of the ranks is
`Matrix.OrthogonalIdempotents.rank_sum`.

## Main results

* `Matrix.orthogonalIdempotents_of_sum_rank_le_rank_sum`: over a field, if `∑ i, B i` is
  idempotent and `∑ i, rank (B i) ≤ rank (∑ i, B i)`, then the `B i` are orthogonal
  idempotents.
* `Matrix.tfae_orthogonalIdempotents_of_isIdempotentElem_sum`: the generalized idempotent
  theorem. Over a field of characteristic zero, if `∑ i, B i` is idempotent, then the three
  conditions above are equivalent.
* `Matrix.orthogonalIdempotents_of_isIdempotentElem_sum`: Hermitian matrices over a star-ordered
  ring with a proper star (for example real symmetric matrices) with an idempotent sum and with
  `B i * B j = 0` for `i ≠ j` are orthogonal idempotents.

## References

* G. P. H. Styan, *Notes on the distribution of quadratic forms in singular normal variables*,
  Technical Report 122, School of Statistics, University of Minnesota, 1969 (University of
  Minnesota Digital Conservancy).
-/

public section

open Module LinearMap

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Field

variable {K : Type*} [Field K] [DecidableEq ι]

/-- The matrix `M` and the endomorphism `toLinAlgEquiv' M` of `ι → K` have the same rank. -/
private lemma finrank_range_toLinAlgEquiv' (M : Matrix ι ι K) :
    finrank K (range (toLinAlgEquiv' M)) = M.rank := by
  have hM : toLinAlgEquiv' M = M.mulVecLin :=
    LinearMap.ext fun v ↦ by rw [toLinAlgEquiv'_apply, mulVecLin_apply]
  rw [hM, finrank_range_mulVecLin]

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
  exact congrArg₂ (· + ·) (finrank_range_toLinAlgEquiv' _)
    (Finset.sum_congr rfl fun i _ ↦ finrank_range_toLinAlgEquiv' (B i))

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
  tfae_have 1 → 3 := fun h ↦ by
    have hidem (o : Option κ) : IsIdempotentElem (Option.elim o (1 - ∑ i, B i) B) :=
      o.rec hB.one_sub h
    have hsum := Module.End.sum_finrank_range_eq_finrank_of_isIdempotentElem
      (sum_toLinAlgEquiv'_option_elim B) fun o ↦ (hidem o).map toLinAlgEquiv'
    rw [sum_finrank_range_toLinAlgEquiv'_option_elim, Module.finrank_fintype_fun_eq_card] at hsum
    have hcard := IsIdempotentElem.rank_one_sub_add_rank hB
    omega
  tfae_have 3 → 2 := fun h ↦ orthogonalIdempotents_of_sum_rank_le_rank_sum hB h.ge
  tfae_have 2 → 3 := fun h ↦ OrthogonalIdempotents.rank_sum h Finset.univ
  tfae_have 2 → 1 := fun h ↦ h.idem
  tfae_finish

end Field

section StarOrderedRing

variable {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R] [DecidableEq ι]

/-- Hermitian square matrices `B i` over a star-ordered ring with a proper star, with an
idempotent sum and with `B i * B j = 0` for `i ≠ j`, are orthogonal idempotents. Over `ℝ` these
are real symmetric matrices. -/
theorem orthogonalIdempotents_of_isIdempotentElem_sum (B : κ → Matrix ι ι R)
    (hBh : ∀ i, (B i).IsHermitian) (hB : IsIdempotentElem (∑ i, B i))
    (hBB : Pairwise fun i j ↦ B i * B j = 0) :
    OrthogonalIdempotents B := by
  refine ⟨fun j ↦ ?_, hBB⟩
  have hmul : B j * ∑ i, B i = B j * B j := by
    rw [Finset.mul_sum, Finset.sum_eq_single j (fun i _ hij ↦ hBB hij.symm)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  -- `B j ^ 3 = B j ^ 2`, since `B j * ∑ i, B i = B j ^ 2` and the sum is idempotent
  have hc : B j * (B j * B j) = B j * B j :=
    calc B j * (B j * B j) = B j * B j * ∑ i, B i := by rw [mul_assoc, hmul]
      _ = B j * B j := by rw [← hmul, mul_assoc, hB.eq]
  have hcb : B j * B j * B j = B j * B j := by rw [mul_assoc, hc]
  have hcc : B j * B j * (B j * B j) = B j * B j := by rw [← mul_assoc, hcb, hcb]
  -- `D = B j ^ 2 - B j` is Hermitian with `D * D = 0`, hence `D = 0`
  have hD : (B j * B j - B j) * (B j * B j - B j) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, hcc, hc, hcb, sub_self]
  have hDh : (B j * B j - B j)ᴴ = B j * B j - B j := by
    rw [conjTranspose_sub, conjTranspose_mul, (hBh j).eq]
  have h0 : B j * B j - B j = 0 := by
    rw [← conjTranspose_mul_self_eq_zero, hDh, hD]
  exact sub_eq_zero.1 h0

end StarOrderedRing

end Matrix
