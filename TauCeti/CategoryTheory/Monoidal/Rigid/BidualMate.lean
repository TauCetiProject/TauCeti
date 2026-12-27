/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Double right adjoint mates

Let `X'` be a right dual of `X` and `X''` a right dual of `X'`, given by exact pairings, and
similarly for `Y`. The right adjoint mate of the right adjoint mate of `f : X ⟶ Y` is a morphism
`X'' ⟶ Y''`, the **double right mate** of `f`. In contrast to the functor
`TauCeti.doubleRightDualFunctor` of a right rigid category, the pairings are arbitrary here, and may
differ for equal objects. So the double right mate of an identity compares two choices of a double
right dual.

The double right mate respects composition and tensor products. The double right dual functor and
its tensorator are double right mates for the chosen duals.

## Main definitions

* `CategoryTheory.ExactPairing.doubleRightMate`: the double right mate.

## Main results

* `CategoryTheory.ExactPairing.doubleRightMate_comp` and
  `CategoryTheory.ExactPairing.doubleRightMate_tensorHom`: composition and tensor products.
* `TauCeti.doubleRightDualFunctor_map_eq_doubleRightMate` and
  `TauCeti.doubleRightDualFunctor_μ_eq_doubleRightMate`: the double right dual functor.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CategoryTheory.ExactPairing

/-- The **double right mate** `X'' ⟶ Y''` of `f : X ⟶ Y`: the right adjoint mate of the right
adjoint mate of `f`. -/
def doubleRightMate {X X' X'' Y Y' Y'' : C} (pX : ExactPairing X X') (pX' : ExactPairing X' X'')
    (pY : ExactPairing Y Y') (pY' : ExactPairing Y' Y'') (f : X ⟶ Y) : X'' ⟶ Y'' :=
  rightMate pY' pX' (rightMate pX pY f)

/-- The double right mate is the right adjoint mate of the right adjoint mate. -/
theorem doubleRightMate_eq {X X' X'' Y Y' Y'' : C} (pX : ExactPairing X X')
    (pX' : ExactPairing X' X'') (pY : ExactPairing Y Y') (pY' : ExactPairing Y' Y'') (f : X ⟶ Y) :
    doubleRightMate pX pX' pY pY' f = rightMate pY' pX' (rightMate pX pY f) :=
  (rfl)

/-- The double right mate of the identity, for the same pairings on both sides, is the identity. -/
@[simp]
theorem doubleRightMate_id {X X' X'' : C} (pX : ExactPairing X X') (pX' : ExactPairing X' X'') :
    doubleRightMate pX pX' pX pX' (𝟙 X) = 𝟙 X'' := by
  rw [doubleRightMate, rightMate_id, rightMate_id]

/-- The double right mate of a composite is the composite of the double right mates. -/
theorem doubleRightMate_comp {X X' X'' Y Y' Y'' Z Z' Z'' : C} (pX : ExactPairing X X')
    (pX' : ExactPairing X' X'') (pY : ExactPairing Y Y') (pY' : ExactPairing Y' Y'')
    (pZ : ExactPairing Z Z') (pZ' : ExactPairing Z' Z'') (f : X ⟶ Y) (g : Y ⟶ Z) :
    doubleRightMate pX pX' pZ pZ' (f ≫ g) =
      doubleRightMate pX pX' pY pY' f ≫ doubleRightMate pY pY' pZ pZ' g := by
  rw [doubleRightMate, doubleRightMate, doubleRightMate, ← comp_rightMate, ← comp_rightMate]

/-- The double right mate of a tensor product, for the tensor products of the pairings, is the
tensor product of the double right mates. -/
@[simp]
theorem doubleRightMate_tensorHom {X₁ X₁' X₁'' Y₁ Y₁' Y₁'' X₂ X₂' X₂'' Y₂ Y₂' Y₂'' : C}
    (pX₁ : ExactPairing X₁ X₁') (pX₁' : ExactPairing X₁' X₁'') (pY₁ : ExactPairing Y₁ Y₁')
    (pY₁' : ExactPairing Y₁' Y₁'') (pX₂ : ExactPairing X₂ X₂') (pX₂' : ExactPairing X₂' X₂'')
    (pY₂ : ExactPairing Y₂ Y₂') (pY₂' : ExactPairing Y₂' Y₂'') (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    doubleRightMate (tensor : ExactPairing (X₁ ⊗ X₂) (X₂' ⊗ X₁'))
        (tensor : ExactPairing (X₂' ⊗ X₁') (X₁'' ⊗ X₂''))
        (tensor : ExactPairing (Y₁ ⊗ Y₂) (Y₂' ⊗ Y₁'))
        (tensor : ExactPairing (Y₂' ⊗ Y₁') (Y₁'' ⊗ Y₂'')) (f ⊗ₘ g) =
      doubleRightMate pX₁ pX₁' pY₁ pY₁' f ⊗ₘ doubleRightMate pX₂ pX₂' pY₂ pY₂' g := by
  rw [doubleRightMate, rightMate_tensorHom, rightMate_tensorHom, doubleRightMate, doubleRightMate]

end CategoryTheory.ExactPairing

namespace TauCeti

variable [RightRigidCategory C]

/-- The double right dual functor sends a morphism to its double right mate for the chosen
duals. -/
theorem doubleRightDualFunctor_map_eq_doubleRightMate {X Y : C} (f : X ⟶ Y) :
    (doubleRightDualFunctor C).map f = doubleRightMate (HasRightDual.exact (X := X))
      (HasRightDual.exact (X := Xᘁ)) (HasRightDual.exact (X := Y))
      (HasRightDual.exact (X := Yᘁ)) f := by
  rw [doubleRightDualFunctor_map, doubleRightMate_eq, rightAdjointMate_eq_rightMate,
    rightAdjointMate_eq_rightMate]

/-- The tensorator `Xᘁᘁ ⊗ Yᘁᘁ ⟶ (X ⊗ Y)ᘁᘁ` of the double right dual functor is the double right
mate of the identity of `X ⊗ Y`, from the tensor products of the chosen duals to the chosen duals of
`X ⊗ Y`. -/
theorem doubleRightDualFunctor_μ_eq_doubleRightMate (X Y : C) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y =
      doubleRightMate (tensor : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ))
        (tensor : ExactPairing (Yᘁ ⊗ Xᘁ) ((Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ))
        (HasRightDual.exact (X := X ⊗ Y)) (HasRightDual.exact (X := (X ⊗ Y)ᘁ)) (𝟙 (X ⊗ Y)) := by
  rw [doubleRightDualFunctor_μ, rightDualTensorIso, rightDualTensorIso, rightDualIso_inv,
    rightDualIso_hom, rightAdjointMate_eq_rightMate, ← comp_rightMate, Category.comp_id,
    doubleRightMate_eq]

end TauCeti
