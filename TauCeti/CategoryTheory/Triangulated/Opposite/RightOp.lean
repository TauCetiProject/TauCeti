/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp

/-!
# The covariant form of a contravariant triangulated functor

A contravariant functor `F : Cᵒᵖ ⥤ D` has the covariant form `F.rightOp : C ⥤ Dᵒᵖ`. If `F`
commutes with the shifts, then so does `F.rightOp`, for the shift on `Dᵒᵖ` in which the shift by `n`
is the opposite of the shift by `-n`. If `F` is triangulated, then `F.rightOp` is triangulated.
Thus the double dual `F.rightOp ⋙ F` of a contravariant triangulated endofunctor is triangulated.
Mathlib's operations on covariant forms (of a transformation, and of a composite with a covariant
functor on either side) are compatible with these commutations.

## Main results

* `CategoryTheory.Functor.commShiftRightOp`: the commutation of `F.rightOp` with the shifts.
* `CategoryTheory.Functor.rightOp_commShiftIso_hom_app` and
  `CategoryTheory.Functor.rightOp_commShiftIso_inv_app`: its components.
* `CategoryTheory.Functor.commShift_natTrans_rightOp`,
  `CategoryTheory.Functor.commShift_rightOpComp_hom` and
  `CategoryTheory.Functor.commShift_rightOpCompOp_hom`: the compatibility with transformations and
  with composition.
* `CategoryTheory.Functor.isTriangulated_rightOp`: `F.rightOp` is triangulated if `F` is.

## References

* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332 (2006), Section 10.1.
* The formulas `rightOp_commShiftIso_hom_app` and `rightOp_commShiftIso_inv_app` are modelled on
  `CategoryTheory.Functor.op_commShiftIso_hom_app` and
  `CategoryTheory.Functor.op_commShiftIso_inv_app` by Sophie Morel, in the Mathlib file
  `Mathlib/CategoryTheory/Triangulated/Opposite/Functor.lean`.
-/

public section

namespace CategoryTheory.Functor

open Limits Opposite Pretriangulated Pretriangulated.Opposite

variable {C D : Type*} [Category* C] [Category* D] (F : Cᵒᵖ ⥤ D)

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]

/-- If a contravariant functor `F` commutes with the shifts, then so does `F.rightOp`. -/
noncomputable instance commShiftRightOp : F.rightOp.CommShift ℤ :=
  inferInstanceAs ((opOp C ⋙ F.op).CommShift ℤ)

/-- The component of the commutation of `F.rightOp` with the shift by `n`, in terms of the
commutation of `F` with the shift by `m = -n`. -/
@[reassoc]
lemma rightOp_commShiftIso_hom_app (X : C) (n m : ℤ) (h : n + m = 0 := by lia) :
    (F.rightOp.commShiftIso n).hom.app X =
      (F.map ((shiftFunctorOpIso C m n (by lia)).hom.app (op X))).op ≫
        ((F.commShiftIso m).inv.app (op X)).op ≫
          (shiftFunctorOpIso D n m h).inv.app (op (F.obj (op X))) := by
  have e : (F.rightOp.commShiftIso n).hom.app X = ((opOp C ⋙ F.op).commShiftIso n).hom.app X := rfl
  rw [e, commShiftIso_comp_hom_app, commShiftIso_opOp_hom_app X n m h,
    op_commShiftIso_hom_app F _ n m h]
  have k {U V W : Cᵒᵖᵒᵖ} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ V) (hbc : b ≫ c = 𝟙 V) :
      F.op.map (a ≫ b) ≫ F.op.map c = F.op.map a := by
    rw [← F.op.map_comp, Category.assoc, hbc, Category.comp_id]
  -- The two comparisons of the shifts on `Cᵒᵖᵒᵖ` cancel. A rewrite does not find them, because
  -- their source is written once with `(shiftFunctor Cᵒᵖ m).op` and once with `op`.
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ ((F.commShiftIso m).inv.app (op X)).op ≫
      (shiftFunctorOpIso D n m h).inv.app (op (F.obj (op X))))
    (k ((shiftFunctorOpIso C m n (by lia)).hom.app (op X)).op
      ((shiftFunctorOpIso Cᵒᵖ n m h).inv.app (op (op X)))
      ((shiftFunctorOpIso Cᵒᵖ n m h).hom.app (op (op X))) (Iso.inv_hom_id_app _ _))

/-- The component of the inverse of the commutation of `F.rightOp` with the shift by `n`, in terms
of the commutation of `F` with the shift by `m = -n`. -/
@[reassoc]
lemma rightOp_commShiftIso_inv_app (X : C) (n m : ℤ) (h : n + m = 0 := by lia) :
    (F.rightOp.commShiftIso n).inv.app X =
      (shiftFunctorOpIso D n m h).hom.app (op (F.obj (op X))) ≫
        ((F.commShiftIso m).hom.app (op X)).op ≫
          (F.map ((shiftFunctorOpIso C m n (by lia)).inv.app (op X))).op := by
  rw [← cancel_epi ((F.rightOp.commShiftIso n).hom.app X), Iso.hom_inv_id_app,
    rightOp_commShiftIso_hom_app F X n m h, Category.assoc, Category.assoc]
  simp [← op_comp]

/-- If a transformation of contravariant functors commutes with the shifts, then so does the
transformation of their covariant forms. -/
instance commShift_natTrans_rightOp {G : Cᵒᵖ ⥤ D} [G.CommShift ℤ] (τ : F ⟶ G)
    [NatTrans.CommShift τ ℤ] : NatTrans.CommShift (NatTrans.rightOp τ) ℤ :=
  inferInstanceAs (NatTrans.CommShift (whiskerLeft (opOp C) (NatTrans.op τ)) ℤ)

variable {E : Type*} [Category* E] [HasShift E ℤ]

/-- The covariant form of `F ⋙ G` is `F.rightOp ⋙ G.op`, compatibly with the shifts. -/
instance commShift_rightOpComp_hom (G : D ⥤ E) [G.CommShift ℤ] :
    NatTrans.CommShift (rightOpComp F G).hom ℤ where
  shift_comm n := by
    ext X
    simp [commShiftIso_comp_hom_app, commShiftIso_comp_inv_app,
      rightOp_commShiftIso_hom_app _ _ n (-n),
      op_commShiftIso_hom_app _ _ n (-n) (add_neg_cancel n)]

/-- The covariant form of `G.op ⋙ F` is `G ⋙ F.rightOp`, compatibly with the shifts. -/
instance commShift_rightOpCompOp_hom (G : E ⥤ C) [G.CommShift ℤ] :
    NatTrans.CommShift (rightOpCompOp G F).hom ℤ where
  shift_comm n := by
    ext X
    simp [commShiftIso_comp_hom_app, commShiftIso_comp_inv_app,
      rightOp_commShiftIso_hom_app _ _ n (-n),
      op_commShiftIso_inv_app _ _ (-n) n (neg_add_cancel n)]

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- If a contravariant functor `F` is triangulated, then so is `F.rightOp`. -/
instance isTriangulated_rightOp [F.IsTriangulated] : F.rightOp.IsTriangulated :=
  inferInstanceAs (opOp C ⋙ F.op).IsTriangulated

end CategoryTheory.Functor
