/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Basic

import Mathlib.Algebra.DirectSum.Basic

/-!
# The category algebra of a one-object category

A ring `A` is the category algebra of the one-object preadditive category `SingleObj Aᵐᵒᵖ`.
The opposite ring appears because composition in the category algebra is diagrammatic.

## Main declarations

* `TauCeti.categoryAlgebraSingleObjRingEquiv`: the one-object comparison with the original ring.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The additive part of `categoryAlgebraSingleObjRingEquiv`. -/
private noncomputable def singleObjAddEquiv (A : Type u) [Ring A] :
    CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+ A :=
  letI : Unique (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ) :=
    uniqueOfSubsingleton (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ)
  (DirectSum.id Aᵐᵒᵖ (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ)).trans MulOpposite.opAddEquiv.symm

private theorem singleObjAddEquiv_apply (A : Type u) [Ring A]
    (a : CategoryAlgebra (SingleObj Aᵐᵒᵖ)) :
    singleObjAddEquiv A a = MulOpposite.unop (a (SingleObj.star _, SingleObj.star _)) := by
  let : Unique (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ) :=
    uniqueOfSubsingleton (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ)
  rw [singleObjAddEquiv, AddEquiv.trans_apply, DirectSum.id_apply,
    MulOpposite.opAddEquiv_symm_apply, Unique.default_eq (SingleObj.star _, SingleObj.star _)]

/-- Evaluation at the unique entry followed by `MulOpposite.unop` identifies the category algebra
of `SingleObj Aᵐᵒᵖ` with `A`. Diagrammatic composition reverses the multiplication in `Aᵐᵒᵖ`, so
this composite is multiplicative. -/
noncomputable def categoryAlgebraSingleObjRingEquiv (A : Type u) [Ring A] :
    CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+* A :=
  AddEquiv.toRingEquiv (singleObjAddEquiv A) fun a b ↦ by
    simp only [singleObjAddEquiv_apply, CategoryAlgebra.mul_apply,
      Fintype.sum_subsingleton _ (SingleObj.star _), SingleObj.comp_as_mul]
    exact MulOpposite.unop_mul _ _

/-- The one-object comparison evaluates the unique matrix entry and applies
`MulOpposite.unop`. -/
@[simp]
theorem categoryAlgebraSingleObjRingEquiv_apply (A : Type u) [Ring A]
    (a : CategoryAlgebra (SingleObj Aᵐᵒᵖ)) :
    categoryAlgebraSingleObjRingEquiv A a =
      MulOpposite.unop (a (SingleObj.star _, SingleObj.star _)) := by
  unfold categoryAlgebraSingleObjRingEquiv AddEquiv.toRingEquiv
  exact singleObjAddEquiv_apply A a

/-- The inverse of the one-object comparison places `MulOpposite.op a` in the unique entry. -/
@[simp]
theorem categoryAlgebraSingleObjRingEquiv_symm_apply (A : Type u) [Ring A]
    [DecidableEq (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ)] (a : A) :
    (categoryAlgebraSingleObjRingEquiv A).symm a =
      DFinsupp.single (β := fun _ : SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ ↦ Aᵐᵒᵖ)
        (SingleObj.star _, SingleObj.star _) (MulOpposite.op a) :=
  (categoryAlgebraSingleObjRingEquiv A).injective <| by
    rw [RingEquiv.apply_symm_apply, categoryAlgebraSingleObjRingEquiv_apply,
      DFinsupp.single_eq_same, MulOpposite.unop_op]

end TauCeti
