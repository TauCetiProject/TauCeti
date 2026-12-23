/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Order.Ring.Units

/-!
# The index of the matrices of positive determinant

Over a linearly ordered commutative ring `R`, the group `GLPos n R` of invertible matrices of
positive determinant is the preimage of the positive units under the determinant. So it is a normal
subgroup of finite index in `GL n R`, of index two when `n` is nonempty.

## Main statements

* `Matrix.GLPos.instNormal`, `Matrix.GLPos.instFiniteIndex`: `GLPos n R` is normal and of finite
  index in `GL n R`.
* `Matrix.GLPos.instFintypeQuotient`: the quotient `GL n R ⧸ GLPos n R` is a finite type.
* `Matrix.GLPos.index_eq_two`: its index is two for nonempty `n`.
-/

public section

namespace Matrix.GLPos

variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- The matrices of positive determinant are the preimage of the positive units under the
determinant. -/
theorem eq_comap_det :
    GLPos n R = (Units.posSubgroup R).comap (GeneralLinearGroup.det (n := n)) :=
  rfl

/-- The matrices of positive determinant form a normal subgroup. -/
instance instNormal : (GLPos n R).Normal :=
  inferInstanceAs ((Units.posSubgroup R).comap (GeneralLinearGroup.det (n := n))).Normal

/-- The matrices of positive determinant form a subgroup of finite index. -/
instance instFiniteIndex : (GLPos n R).FiniteIndex :=
  have : (Units.posSubgroup R).FiniteIndex := ⟨by simp [Units.index_posSubgroup]⟩
  inferInstanceAs ((Units.posSubgroup R).comap (GeneralLinearGroup.det (n := n))).FiniteIndex

/-- The quotient of `GL n R` by the matrices of positive determinant is a finite type. -/
noncomputable instance instFintypeQuotient : Fintype (GL n R ⧸ GLPos n R) :=
  Subgroup.fintypeQuotientOfFiniteIndex

/-- For nonempty `n`, the matrices of positive determinant form a subgroup of index two. -/
theorem index_eq_two [Nonempty n] : (GLPos n R).index = 2 := by
  rw [eq_comap_det, Subgroup.index_comap_of_surjective _ GeneralLinearGroup.det_surjective,
    Units.index_posSubgroup]

end Matrix.GLPos
