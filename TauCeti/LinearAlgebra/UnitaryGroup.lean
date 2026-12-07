/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The adjugate of a special unitary matrix

For a unitary matrix the conjugate transpose is a right inverse, so the adjugate is the
determinant times the conjugate transpose (`Matrix.adjugate_eq_det_smul_of_mul_eq_one`). For a
special unitary matrix the two agree. This turns `star` on `Matrix.specialUnitaryGroup n α` into a
polynomial expression in the entries, which is what makes the small special unitary groups
computable by hand.

## Main results

* `Matrix.specialUnitaryGroup.star_eq_adjugate`: the conjugate transpose of a special
  unitary matrix is its adjugate.
* `Matrix.specialUnitaryGroup.apply_one_one_and_apply_one_zero`: in degree two the lower row of a
  special unitary matrix is `(-star b, star a)` for the top row `(a, b)`.
-/

public section

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α] [StarRing α]

/-- The conjugate transpose of a special unitary matrix is its adjugate: it is the inverse, and
for determinant one the inverse is the adjugate. -/
theorem star_eq_adjugate (g : specialUnitaryGroup n α) :
    star (g : Matrix n n α) = (g : Matrix n n α).adjugate := by
  obtain ⟨hU, hdet⟩ := mem_specialUnitaryGroup_iff.mp g.property
  rw [adjugate_eq_det_smul_of_mul_eq_one (mem_unitaryGroup_iff.mp hU), hdet, one_smul]

/-- **The lower row of a special unitary matrix of degree two.** For `g` in
`specialUnitaryGroup (Fin 2) α`, `g 1 1 = star (g 0 0)` and `g 1 0 = -star (g 0 1)`: compare the
entries of `star g` and of the adjugate of `g`. -/
theorem apply_one_one_and_apply_one_zero {α : Type*} [CommRing α] [StarRing α]
    (g : specialUnitaryGroup (Fin 2) α) :
    (g : Matrix (Fin 2) (Fin 2) α) 1 1 = star ((g : Matrix (Fin 2) (Fin 2) α) 0 0) ∧
      (g : Matrix (Fin 2) (Fin 2) α) 1 0 = -star ((g : Matrix (Fin 2) (Fin 2) α) 0 1) := by
  have h := star_eq_adjugate g
  rw [adjugate_fin_two] at h
  refine ⟨by simpa using (congrFun (congrFun h 0) 0).symm, ?_⟩
  exact neg_eq_iff_eq_neg.mp (by simpa using (congrFun (congrFun h 1) 0).symm)

end Matrix.specialUnitaryGroup
