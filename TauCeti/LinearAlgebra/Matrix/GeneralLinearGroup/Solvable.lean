/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Solvable

/-!
# Solvability of general linear groups

Over a commutative ring `R`, the determinant has abelian image and its kernel is the special
linear group. This reduces solvability of `GLₙ(R)` to solvability of `SLₙ(R)`. For a field `F`,
the classification of solvable `SL₂(F)` gives the same criterion for `GL₂(F)`. The only
possibilities are the fields with two and three elements.

## Main declarations

* `TauCeti.Matrix.GeneralLinearGroup.isSolvable_iff` reduces solvability to the special linear
  group.
* `TauCeti.Matrix.GeneralLinearGroup.isSolvable_fin_two_iff` characterises the fields over which
  `GL₂` is solvable.
* `TauCeti.Matrix.GeneralLinearGroup.not_isSolvable_fin_two`: `GL₂` is not solvable when the
  field contains an element outside the roots of `X * (X² - 1)`.
* `TauCeti.Matrix.GeneralLinearGroup.not_isSolvable_fin_two_of_infinite`: the infinite-field
  specialization.
-/

public section

open scoped MatrixGroups

namespace TauCeti.Matrix.GeneralLinearGroup

universe u

/-- Over a commutative ring, the general linear group is solvable exactly when the special
linear group is solvable. -/
theorem isSolvable_iff (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R] :
    Group.IsSolvable (GL ι R) ↔ Group.IsSolvable (_root_.Matrix.SpecialLinearGroup ι R) :=
  ⟨fun _ ↦ Group.isSolvable_of_isSolvable_injective
    (f := Matrix.SpecialLinearGroup.toGL) Matrix.SpecialLinearGroup.toGL_injective,
    fun _ ↦ Group.isSolvable_of_ker_le_range Matrix.SpecialLinearGroup.toGL
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.range_toGL_eq_ker_det.ge⟩

/-- The group `GL₂(F)` is solvable exactly when `F` is finite with at most three elements. -/
theorem isSolvable_fin_two_iff (F : Type*) [Field F] :
    Group.IsSolvable (GL (Fin 2) F) ↔ Finite F ∧ Nat.card F ≤ 3 :=
  (isSolvable_iff (Fin 2) F).trans (SpecialLinearGroup.isSolvable_fin_two_iff F)

/-- The general linear group `GL₂(F)` is not solvable if `F` contains a nonzero element whose
square is not one. -/
theorem not_isSolvable_fin_two (F : Type u) [Field F]
    (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) : ¬ Group.IsSolvable (GL (Fin 2) F) :=
  (isSolvable_iff (Fin 2) F).not.mpr (SpecialLinearGroup.not_isSolvable_fin_two F hF)

/-- The general linear group `GL₂` over an infinite field is not solvable. -/
theorem not_isSolvable_fin_two_of_infinite (F : Type u) [Field F] [Infinite F] :
    ¬ Group.IsSolvable (GL (Fin 2) F) :=
  (isSolvable_iff (Fin 2) F).not.mpr (SpecialLinearGroup.not_isSolvable_fin_two_of_infinite F)

end TauCeti.Matrix.GeneralLinearGroup
