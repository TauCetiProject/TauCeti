/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Equivariant precomposition on morphisms

Precomposition commutes with the action of the target endomorphisms by postcomposition.
`CategoryTheory.End.precompMulActionHom` bundles this map and respects identities
and composition in the source. For an isomorphism of sources,
`CategoryTheory.End.precompMulActionHom_bijective` gives a bijection on morphisms.
-/

public section

namespace CategoryTheory.End

variable {C : Type*} [Category C] {W X Y Z : C}

/-- Precomposition by `a : Z ⟶ X` as an `End Y`-equivariant map `f ↦ a ≫ f`
from `X ⟶ Y` to `Z ⟶ Y`. -/
def precompMulActionHom (Y : C) (a : Z ⟶ X) : (X ⟶ Y) →[End Y] (Z ⟶ Y) where
  toFun f := a ≫ f
  map_smul' r f := by simp only [id_eq, End.smul_right, Category.assoc]

/-- The equivariant map sends a morphism to its composite with `a`. -/
@[simp]
theorem precompMulActionHom_apply (a : Z ⟶ X) (f : X ⟶ Y) :
    precompMulActionHom Y a f = a ≫ f := (rfl)

/-- Precomposition by the identity is the identity equivariant map. -/
@[simp]
theorem precompMulActionHom_id (Y : C) :
    precompMulActionHom Y (𝟙 X) = MulActionHom.id (End Y) := by
  ext f
  simp only [precompMulActionHom_apply, MulActionHom.id_apply, Category.id_comp]

/-- Precomposition reverses the order of composition. -/
@[simp]
theorem precompMulActionHom_comp (Y : C) (b : W ⟶ Z) (a : Z ⟶ X) :
    precompMulActionHom Y (b ≫ a) =
      (precompMulActionHom Y b).comp (precompMulActionHom Y a) := by
  ext f
  simp only [precompMulActionHom_apply, MulActionHom.comp_apply, Category.assoc]

/-- Precomposition by an invertible arrow is bijective on morphisms into `Y`. -/
theorem precompMulActionHom_bijective (Y : C) (a : Z ⟶ X) [IsIso a] :
    Function.Bijective (precompMulActionHom Y a) := by
  have h : ⇑(precompMulActionHom Y a) = fun f ↦ a ≫ f :=
    funext (precompMulActionHom_apply a)
  rw [h]
  exact ((asIso a).symm.homFromEquiv (Z := Y)).bijective

end CategoryTheory.End
