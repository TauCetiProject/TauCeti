/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Values of the ring equivalence underlying an isomorphism of commutative rings

Mathlib's `CategoryTheory.Iso.commRingCatIsoToRingEquiv` turns an isomorphism `e : R ≅ S` in
`CommRingCat` into a ring equivalence `R ≃+* S`, and describes the latter as a ring homomorphism.
Here are its values on elements: they are those of `e.hom`, and those of its inverse are the values
of `e.inv`.
-/

public section

universe u

namespace CategoryTheory.Iso

variable {R S : CommRingCat.{u}} (e : R ≅ S)

/-- The ring equivalence underlying an isomorphism `e` of commutative rings sends `x` to
`e.hom x`. -/
@[simp]
theorem commRingCatIsoToRingEquiv_apply (x : R) : e.commRingCatIsoToRingEquiv x = e.hom x :=
  RingHom.congr_fun e.commRingCatIsoToRingEquiv_toRingHom x

/-- The inverse of the ring equivalence underlying an isomorphism `e` of commutative rings sends `y`
to `e.inv y`. -/
@[simp]
theorem commRingCatIsoToRingEquiv_symm_apply (y : S) :
    e.commRingCatIsoToRingEquiv.symm y = e.inv y := by
  rw [RingEquiv.symm_apply_eq, commRingCatIsoToRingEquiv_apply, inv_hom_id_apply]

end CategoryTheory.Iso
