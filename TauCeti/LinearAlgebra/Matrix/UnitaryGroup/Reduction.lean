/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Reducing isometries at a split place

For a reduction that does not commute with the involution, the images of a matrix and its
conjugate transpose need not be related for an arbitrary matrix. For an isometry of a form
that stays invertible, the unitary equation determines the conjugate transpose from the
reduced matrix. In particular, a congruence to the identity at one place implies the same
congruence at its conjugate.
-/

public section

namespace Matrix.unitaryGroupOf

/-- If the reduction of an isometry is the identity, so is the reduction of its conjugate
transpose, provided the form is invertible after reduction. The ring map need not preserve star. -/
theorem conjTranspose_map_eq_one {n R S : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] [Semiring S] {A : Matrix n n R} (g : unitaryGroupOf A)
    (f : R →+* S) (hA : IsUnit (A.map f)) (hg : ((g : GL n R) : Matrix n n R).map f = 1) :
    (((g : GL n R) : Matrix n n R)ᴴ).map f = 1 := by
  have h := congrArg (fun B : Matrix n n R ↦ B.map f) (conjTranspose_mul_mul_cancel g)
  simp only [Matrix.map_mul, hg, Matrix.mul_one] at h
  exact hA.mul_left_inj.mp (h.trans (Matrix.one_mul _).symm)

end Matrix.unitaryGroupOf
