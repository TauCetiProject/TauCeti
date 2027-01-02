/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef

/-!
# Counterexamples for Albert's criterion and the shorted matrix

Let `M = [[A, B], [Bᴴ, D]]` and let `G` be a matrix. Albert's criterion
(`Matrix.posSemidef_fromBlocks_iff`) says that when `A G A = A`, the matrix `M` is positive
semidefinite exactly when `A` is, `A G B = B` and `D - Bᴴ G B` is. The shorted-matrix theorem
(`Matrix.PosSemidef.isGreatest_shorted`) says that when `M` is positive semidefinite and
`A G A = A`, the matrix `D - Bᴴ G B` is the greatest `X` in the Loewner order with
`M - [[0, 0], [0, X]]` positive semidefinite. The examples below use `1 × 1` blocks over every
nontrivial star-ordered ring, such as `ℝ`, or `ℂ` with its `ComplexOrder`. They show that the
converse direction of Albert's criterion needs the range condition `A G B = B`, that its forward
direction needs `A G A = A`, and that the shorted-matrix theorem needs both of its hypotheses:

* `A = 0`, `G = 0`, `B = 1`, `D = 1`: here `A G A = A`, and `A` and `D - Bᴴ G B = 1` are positive
  semidefinite, yet `M` is not, because `A G B = 0 ≠ B`. For the same `M`, no `X` at all makes
  `M - [[0, 0], [0, X]]` positive semidefinite, so the shorted matrix needs `M` positive
  semidefinite.
* `A = 1`, `G = 0`, `B = 1`, `D = 1`: here `M` is positive semidefinite but `A G A ≠ A`. The
  range condition `A G B = B` fails, and `M - [[0, 0], [0, D - Bᴴ G B]]` is not positive
  semidefinite, so the forward direction of Albert's criterion and the shorted-matrix theorem
  both need `A G A = A`.

## References

* A. Albert, *Conditions for positive and nonnegative definiteness in terms of
  pseudoinverses*, SIAM J. Appl. Math. 17 (1969), 434–440.
* J. Gallier, *The Schur complement and symmetric positive semidefinite (and definite)
  matrices*, notes, University of Pennsylvania (2019), Theorem 4.3.
-/

public section

open Matrix

namespace TauCeti.SchurComplementExamples

variable (R : Type*) [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Nontrivial R]

/-- For every `d`, the matrix `[[0, 1], [1, d]]` is not positive semidefinite. -/
private theorem not_posSemidef_fromBlocks_zero_one_one (d : Matrix Unit Unit R) :
    ¬(fromBlocks (0 : Matrix Unit Unit R) 1 1 d).PosSemidef := by
  intro hM
  -- Positive semidefiniteness would give `0 ≤ d`, so the form at `(-(1 + d), 1)`, which is
  -- `-2 - star d`, would be negative.
  have hd : 0 ≤ star (d () ()) := star_nonneg_iff.2 (by simpa using hM.diag_nonneg (i := .inr ()))
  let v : Unit ⊕ Unit → R := Sum.elim (fun _ ↦ -(1 + d () ())) fun _ ↦ 1
  have h : star v ⬝ᵥ (fromBlocks 0 1 1 d *ᵥ v) + star (d () ()) + (1 + 1) = 0 := by
    simp [v, dotProduct, mulVec, Fintype.sum_sum_type]
    abel
  have h2 : (1 : R) + 1 ≤ 0 :=
    h ▸ le_add_of_nonneg_left (add_nonneg (hM.dotProduct_mulVec_nonneg v) hd)
  exact zero_ne_one (((le_add_of_nonneg_right zero_le_one).trans h2).antisymm zero_le_one).symm

/-- Albert's criterion needs the range condition `A * G * B = B` in its converse direction.
With a zero pivot, `A` and the generalized Schur complement `D - Bᴴ * G * B` are positive
semidefinite and `G` is a generalized inverse of `A`, but the block matrix is not positive
semidefinite. -/
theorem not_posSemidef_fromBlocks_of_mul_mul_ne :
    let +zeta A : Matrix Unit Unit R := 0
    let +zeta G : Matrix Unit Unit R := 0
    let +zeta B : Matrix Unit Unit R := 1
    let +zeta D : Matrix Unit Unit R := 1
    A * G * A = A ∧ A.PosSemidef ∧ (D - Bᴴ * G * B).PosSemidef ∧ A * G * B ≠ B ∧
      ¬(fromBlocks A B Bᴴ D).PosSemidef := by
  refine ⟨by simp, .zero, by simpa using PosSemidef.one, by simp, ?_⟩
  simpa using not_posSemidef_fromBlocks_zero_one_one R 1

/-- The shorted-matrix theorem needs the block matrix to be positive semidefinite. For the
matrix `[[0, 1], [1, 1]]`, no `X` makes `M - [[0, 0], [0, X]]` positive semidefinite, so the set
of such `X` is empty and has no greatest element. -/
theorem setOf_posSemidef_fromBlocks_sub_eq_empty :
    let +zeta A : Matrix Unit Unit R := 0
    let +zeta B : Matrix Unit Unit R := 1
    let +zeta D : Matrix Unit Unit R := 1
    {X : Matrix Unit Unit R | (fromBlocks A B Bᴴ D - fromBlocks 0 0 0 X).PosSemidef} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun X hX ↦ ?_
  -- Subtracting `X` only changes the lower right block, and `A = 0` with `B ≠ 0` already fails.
  have h : fromBlocks (0 : Matrix Unit Unit R) 1 (1 : Matrix Unit Unit R)ᴴ 1 -
      fromBlocks 0 0 0 X = fromBlocks 0 1 1 (1 - X) := by
    simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rw [Set.mem_ofPred_eq, h] at hX
  exact not_posSemidef_fromBlocks_zero_one_one R _ hX

/-- The forward direction of Albert's criterion needs `A * G * A = A`. The all-ones matrix is
positive semidefinite, but `G = 0` is not a generalized inverse of the pivot `A = 1`, and the
range condition `A * G * B = B` fails. -/
theorem mul_mul_ne_of_posSemidef_fromBlocks :
    let +zeta A : Matrix Unit Unit R := 1
    let +zeta G : Matrix Unit Unit R := 0
    let +zeta B : Matrix Unit Unit R := 1
    let +zeta D : Matrix Unit Unit R := 1
    (fromBlocks A B Bᴴ D).PosSemidef ∧ A * G * A ≠ A ∧ A * G * B ≠ B := by
  refine ⟨?_, by simp, by simp⟩
  exact (posSemidef_fromBlocks_iff_of_mul_eq (U := 1) (by simp)).2
    ⟨.one, by simpa using PosSemidef.zero⟩

/-- The shorted-matrix theorem needs `A * G * A = A`. The all-ones matrix is positive
semidefinite, but for `G = 0` the matrix `M - [[0, 0], [0, D - Bᴴ * G * B]] = [[1, 1], [1, 0]]`
is not positive semidefinite, so `D - Bᴴ * G * B` is not even a candidate for the greatest
element. -/
theorem not_posSemidef_fromBlocks_sub_of_mul_mul_ne :
    let +zeta A : Matrix Unit Unit R := 1
    let +zeta G : Matrix Unit Unit R := 0
    let +zeta B : Matrix Unit Unit R := 1
    let +zeta D : Matrix Unit Unit R := 1
    (fromBlocks A B Bᴴ D).PosSemidef ∧ A * G * A ≠ A ∧
      ¬(fromBlocks A B Bᴴ D - fromBlocks 0 0 0 (D - Bᴴ * G * B)).PosSemidef := by
  refine ⟨(mul_mul_ne_of_posSemidef_fromBlocks R).1, by simp, ?_⟩
  have h : fromBlocks (1 : Matrix Unit Unit R) 1 (1 : Matrix Unit Unit R)ᴴ 1 -
        fromBlocks 0 0 0 (1 - (1 : Matrix Unit Unit R)ᴴ * 0 * 1) = fromBlocks 1 1 1 0 := by
    simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  -- Swapping the two coordinates gives `[[0, 1], [1, 1]]`.
  rw [h]
  intro hM
  have hM' := hM.submatrix Sum.swap
  rw [fromBlocks_submatrix_sum_swap_sum_swap] at hM'
  exact not_posSemidef_fromBlocks_zero_one_one R 1 hM'

end TauCeti.SchurComplementExamples
