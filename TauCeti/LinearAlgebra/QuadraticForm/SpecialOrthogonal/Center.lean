/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Center
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.SepClosed

/-!
# The center of an odd-dimensional special orthogonal group

Let `Q` be a nondegenerate quadratic form on a finite-dimensional vector space `V` of odd dimension
over a separably closed field in which `2` is invertible. The special orthogonal group `SO(Q)` has
trivial center (`QuadraticMap.center_specialOrthogonalGroup_eq_bot_of_odd_finrank`).

Over such a field `Q` is isometric to the standard sum of squares
(`QuadraticForm.equivalent_weightedSumSquares_one_iff_finrank_eq`), which identifies `SO(Q)` with
the matrix group `SO(n)` (`TauCeti.specialOrthogonalGroupEquivMatrix`). In odd dimension the
latter has trivial center (`Matrix.SpecialOrthogonalGroup.eq_one_of_mem_center_of_odd`): an
element of `SO(n)` commuting with every element of `SO(n)` is a scalar `c`, orthogonality gives
`c² = 1`, and its determinant `cⁿ = 1` with `n` odd forces `c = 1`. In positive even dimension
`-1` is a nontrivial central element, so oddness is needed.

This is the input that makes the center of an odd-dimensional Spin group the kernel `{1, -1}` of
its double cover of `SO(Q)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 24.
-/

public section

open Module TauCeti.QuadraticMap

namespace QuadraticMap

variable {K V : Type*} [Field K] [IsSepClosed K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V]

/-- The special orthogonal group of a nondegenerate quadratic form on an odd-dimensional space over
a separably closed field in which `2` is invertible has trivial center. -/
theorem center_specialOrthogonalGroup_eq_bot_of_odd_finrank (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hodd : Odd (finrank K V)) :
    Subgroup.center (specialOrthogonalGroup Q) = ⊥ := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos hodd.pos
  obtain ⟨e⟩ := (QuadraticForm.equivalent_weightedSumSquares_one_iff_finrank_eq Q hQ _).2 rfl
  have hstd : weightedSumSquares K (1 : Fin (finrank K V) → K) =
      Matrix.toQuadraticForm' (1 : Matrix (Fin (finrank K V)) (Fin (finrank K V)) K) := by
    rw [← Matrix.toQuadraticForm'_diagonal, Matrix.diagonal_one']
  let φ := TauCeti.specialOrthogonalGroupEquivMatrix
    ((isUnit_of_invertible (2 : K)).isSMulRegular K) (e.trans (IsometryEquiv.ofEq hstd))
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => φ.injective ?_
  rw [map_one]
  exact Matrix.SpecialOrthogonalGroup.eq_one_of_mem_center_of_odd
    (isUnit_of_invertible (2 : K)).isRegular (φ g) (by simpa using hodd)
    (MulEquivClass.apply_mem_center φ hg)

end QuadraticMap
