/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Basic

/-!
# The category algebra of a one-object category

For a ring `A`, the category algebra of `SingleObj Aᵐᵒᵖ` recovers `A`.
The opposite ring compensates for the order of diagrammatic composition.
-/

public section

open CategoryTheory

namespace TauCeti

open CategoryAlgebra in
/-- Taking the unique entry and unopping it identifies the category algebra of
`SingleObj Aᵐᵒᵖ` with the ring `A`. -/
noncomputable def categoryAlgebraSingleObjRingEquiv (A : Type*) [Ring A] :
    CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+* A where
  toFun a := MulOpposite.unop (a (SingleObj.star _, SingleObj.star _))
  invFun a := single (SingleObj.star _, SingleObj.star _) (MulOpposite.op a)
  left_inv a := by
    apply CategoryAlgebra.ext
    intro p
    have hp : p = (SingleObj.star _, SingleObj.star _) := Subsingleton.elim _ _
    subst p
    rw [single_apply_same, MulOpposite.op_unop]
  right_inv a := by
    beta_reduce
    rw [single_apply_same, MulOpposite.unop_op]
  map_mul' a b := by
    have hstar : (default : SingleObj Aᵐᵒᵖ) = SingleObj.star _ := Subsingleton.elim _ _
    rw [CategoryAlgebra.mul_apply, Fintype.sum_unique, hstar, SingleObj.comp_as_mul,
      MulOpposite.unop_mul]
  map_add' a b := by rw [CategoryAlgebra.add_apply, MulOpposite.unop_add]

/-- The one-object comparison sends a matrix to the unop of its unique entry. -/
@[simp]
theorem categoryAlgebraSingleObjRingEquiv_apply (A : Type*) [Ring A]
    (a : CategoryAlgebra (SingleObj Aᵐᵒᵖ)) :
    categoryAlgebraSingleObjRingEquiv A a =
      MulOpposite.unop (a (SingleObj.star _, SingleObj.star _)) := (rfl)

/-- The inverse of the one-object comparison inserts the opposite element into the unique entry. -/
@[simp]
theorem categoryAlgebraSingleObjRingEquiv_symm_apply (A : Type*) [Ring A] (a : A) :
    (categoryAlgebraSingleObjRingEquiv A).symm a =
      CategoryAlgebra.single (SingleObj.star _, SingleObj.star _) (MulOpposite.op a) := (rfl)

end TauCeti
