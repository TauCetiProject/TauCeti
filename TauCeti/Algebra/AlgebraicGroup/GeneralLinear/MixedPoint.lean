/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule

/-!
# Mixed points of `GLₙ`

The standard representation of `GLₙ` is faithful, so a point of `GLₙ` with values in a field `K` of
characteristic zero is mixed relative to `q > 1` (`TauCeti.HopfAlgebra.IsMixedPoint`) exactly when
the invertible matrix it names is, that is when every eigenvalue of the matrix is a Weil `q`-number
of some integer weight. For a diagonal matrix the eigenvalues are the diagonal entries.

## Main results

* `TauCeti.GeneralLinear.isMixedPoint_iff_isMixed_mulVecLin`: a point of `GLₙ` is mixed exactly when
  its matrix is.
* `TauCeti.GeneralLinear.isMixedPoint_diagGL_iff`: a diagonal matrix is mixed exactly when its
  entries are Weil `q`-numbers of integer weights.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
-/

public section

open Polynomial WithConv TauCeti.HopfAlgebra

namespace TauCeti.GeneralLinear

universe u w

variable {n : ℕ} {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}

/-- **Mixed points of `GLₙ`.** For `q > 1`, a point of `GLₙ` is mixed relative to `q` exactly when
the invertible matrix it names acts on `Kⁿ` by a mixed endomorphism. -/
theorem isMixedPoint_iff_isMixed_mulVecLin (hq : 1 < q)
    {g : WithConv (coordinateHopfAlgebra k n →ₐ[k] K)} :
    IsMixedPoint q g ↔
      IsMixed q (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) K).mulVecLin := by
  let _ := standardComodule k n
  rw [isMixedPoint_iff_isMixed_endOfPoint_of_isFaithful (isFaithful_standardComodule k n) hq]
  exact isMixed_iff_of_charpoly_eq (by
    rw [Matrix.charpoly_mulVecLin, charpoly_endOfPoint_standardComodule])

/-- **Diagonal mixed points.** For `q > 1`, an invertible diagonal matrix is a mixed point of `GLₙ`
exactly when each diagonal entry is a Weil `q`-number of some integer weight. -/
theorem isMixedPoint_diagGL_iff (hq : 1 < q) {d : Fin n → Kˣ} :
    IsMixedPoint q (generalLinearToPoint (R := k) n (Matrix.GeneralLinearGroup.diagonal d)) ↔
      ∀ i, ∃ m : ℤ, IsWeilNumber q m (d i : K) := by
  rw [isMixedPoint_iff_isMixed_mulVecLin hq, pointToGeneralLinear_generalLinearToPoint,
    Matrix.GeneralLinearGroup.coe_diagonal_apply,
    isMixed_iff_forall_mem_aroots (AlgebraicClosure K), Matrix.charpoly_mulVecLin,
    Matrix.charpoly_diagonal]
  -- The roots of `∏ (X - dᵢ)` are the entries `dᵢ`.
  simp [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, X_ne_C]

/-- `diag(2, 1)` is a mixed point of `GL₂` relative to `4`: its eigenvalues `2` and `1` are Weil
`4`-numbers of weights `1` and `0`. -/
example : IsMixedPoint 4 (generalLinearToPoint (R := ℚ) 2
    (Matrix.GeneralLinearGroup.diagonal ![Units.mk0 (2 : ℚ) two_ne_zero, 1])) := by
  rw [isMixedPoint_diagGL_iff (by norm_num)]
  intro i
  fin_cases i
  · refine ⟨1, isWeilNumber_ratCast_iff.mpr ⟨by norm_num, ?_⟩⟩
    rw [Int.cast_one, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
    simp
  · exact ⟨0, by simpa using isWeilNumber_one (K := ℚ) (by norm_num : (1 : ℝ) < 4)⟩

end TauCeti.GeneralLinear
