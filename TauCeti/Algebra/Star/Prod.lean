/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarAlgHom

/-!
# Coordinate exchange of star algebras

The swap of the factors of a product preserves its star algebra operations.
-/

public section

namespace TauCeti

variable (R : Type*) {A B : Type*} [Add A] [Mul A] [Star A] [SMul R A]
  [Add B] [Mul B] [Star B] [SMul R B]

/-- Swapping the coordinates of a product preserves addition, multiplication, star, and the
scalar action. -/
def starAlgEquivProdComm : A × B ≃⋆ₐ[R] B × A where
  __ := Equiv.prodComm A B
  map_add' x y := by simpa only [Equiv.toFun_as_coe, Equiv.coe_prodComm] using Prod.swap_add x y
  map_mul' x y := by simpa only [Equiv.toFun_as_coe, Equiv.coe_prodComm] using Prod.swap_mul x y
  map_star' x := by simp only [Equiv.toFun_as_coe, Equiv.coe_prodComm, Prod.star_def, Prod.swap]
  map_smul' r x := by
    simpa only [Equiv.toFun_as_coe, Equiv.coe_prodComm] using Prod.smul_swap r x

/-- The star algebra equivalence of the two product orders swaps the coordinates. -/
@[simp]
theorem starAlgEquivProdComm_apply (x : A × B) :
    (starAlgEquivProdComm R : A × B ≃⋆ₐ[R] B × A) x = x.swap :=
  calc
    _ = Equiv.prodComm A B x := (rfl)
    _ = x.swap := congrFun (Equiv.coe_prodComm A B) x

/-- The inverse swaps the coordinates in the reverse product order. -/
@[simp]
theorem starAlgEquivProdComm_symm :
    (starAlgEquivProdComm R : A × B ≃⋆ₐ[R] B × A).symm = starAlgEquivProdComm R := by
  apply StarAlgEquiv.ext
  intro x
  rw [StarAlgEquiv.symm_apply_eq]
  simp

end TauCeti
