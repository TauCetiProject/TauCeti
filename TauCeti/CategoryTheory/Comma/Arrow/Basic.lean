/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Comma
public import TauCeti.CategoryTheory.Comma.Arrow.Hom

/-!
# Basic structure on arrow categories

Arrow categories inherit local smallness and colimits of a given size from their base category. The
functor `TauCeti.identityArrow` sends an object to its identity arrow. It is right adjoint to the
codomain functor (`TauCeti.rightFuncIdentityArrowAdjunction`), so the codomain functor preserves all
colimits.
-/

public section

universe w w' v u

namespace TauCeti

open CategoryTheory CategoryTheory.Arrow

variable {I : Type*} [Category* I]

/-- The functor that includes a category as the identity arrows of its arrow category. -/
def identityArrow : I ⥤ Arrow I where
  obj i := Arrow.mk (𝟙 i)
  map f := Arrow.homMk f f (by simp)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- The diagonal object at a stage is the identity arrow of that stage. -/
@[simp]
theorem identityArrow_obj (i : I) : (identityArrow : I ⥤ Arrow I).obj i = Arrow.mk (𝟙 i) := by
  unfold identityArrow
  rfl

/-- The left side of an identity-arrow square is the given map. -/
@[simp]
theorem identityArrow_map_left {i j : I} (f : i ⟶ j) :
    eqToHom (congrArg Arrow.left (identityArrow_obj i)).symm ≫
      ((identityArrow : I ⥤ Arrow I).map f).left ≫
      eqToHom (congrArg Arrow.left (identityArrow_obj j)) = f := by
  unfold identityArrow
  -- Both endpoint equalities are reflexive on the defining identity arrows.
  change 𝟙 _ ≫ f ≫ 𝟙 _ = f
  simp only [Category.id_comp, Category.comp_id]

/-- The right side of an identity-arrow square is the given map. -/
@[simp]
theorem identityArrow_map_right {i j : I} (f : i ⟶ j) :
    eqToHom (congrArg Arrow.right (identityArrow_obj i)).symm ≫
      ((identityArrow : I ⥤ Arrow I).map f).right ≫
      eqToHom (congrArg Arrow.right (identityArrow_obj j)) = f := by
  unfold identityArrow
  -- Both endpoint equalities are reflexive on the defining identity arrows.
  change 𝟙 _ ≫ f ≫ 𝟙 _ = f
  simp only [Category.id_comp, Category.comp_id]

/-- The identity-arrow map, transported to the displayed identity arrows. -/
@[simp]
theorem identityArrow_map_transported {i j : I} (f : i ⟶ j) :
    eqToHom (identityArrow_obj i).symm ≫ (identityArrow : I ⥤ Arrow I).map f ≫
      eqToHom (identityArrow_obj j) = Arrow.homMk f f (by simp) := by
  apply Arrow.hom_ext
  · simpa only [Arrow.comp_left, Arrow.eqToHom_left, Arrow.homMk_left]
      using identityArrow_map_left f
  · simpa only [Arrow.comp_right, Arrow.eqToHom_right, Arrow.homMk_right]
      using identityArrow_map_right f

/-- A square from an arrow to an identity is determined by the map out of its target. -/
def rightFuncIdentityArrowAdjunction : (rightFunc : Arrow I ⥤ I) ⊣ identityArrow :=
  Adjunction.mkOfHomEquiv
    { homEquiv a i :=
        { toFun := fun f ↦ Arrow.homMk (a.hom ≫ f) f (by simp [identityArrow])
          invFun := fun f ↦ f.right
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Arrow.hom_ext_of_mono_hom (g := Arrow.mk (𝟙 i)) rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun {_ _ i} _ _ ↦
        Arrow.hom_ext_of_mono_hom (g := Arrow.mk (𝟙 i)) rfl }

/-- The unit of the adjunction at an arrow is the canonical map to the identity of its target. -/
@[simp]
theorem rightFuncIdentityArrowAdjunction_unit_app (a : Arrow I) :
    rightFuncIdentityArrowAdjunction.unit.app a =
      a.toMkId ≫ eqToHom (identityArrow_obj a.right).symm := by
  -- The displayed identity arrow is the value of `identityArrow`, so the transport is trivial.
  change _ = a.toMkId ≫ 𝟙 (Arrow.mk (𝟙 a.right))
  rw [Category.comp_id]
  refine Arrow.hom_ext_of_mono_hom (g := Arrow.mk (𝟙 a.right)) ?_
  rw [Arrow.toMkId_right, ← Adjunction.homEquiv_id, rightFuncIdentityArrowAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  -- The hom-set equivalence sends `f` to `Arrow.homMk (a.hom ≫ f) f`, here with `f = 𝟙 a.right`.
  -- Rewriting with `Equiv.coe_fn_mk` fails, since its codomain is stated with `identityArrow`.
  exact Arrow.homMk_right (g := Arrow.mk (𝟙 a.right)) (a.hom ≫ 𝟙 a.right) (𝟙 a.right) (by simp)

end TauCeti

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- Arrow categories inherit local smallness from the base category. -/
instance Arrow.locallySmall [LocallySmall.{w} C] : LocallySmall.{w} (Arrow C) :=
  inferInstanceAs (LocallySmall.{w} (Comma (𝟭 C) (𝟭 C)))

/-- Arrow categories inherit colimits of a given size, computed pointwise. -/
noncomputable instance Arrow.hasColimitsOfSize [HasColimitsOfSize.{w, w'} C] :
    HasColimitsOfSize.{w, w'} (Arrow C) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- The codomain functor of `Arrow C` is a left adjoint: its right adjoint sends an object to its
identity. -/
instance Arrow.isLeftAdjoint_rightFunc : (Arrow.rightFunc : Arrow C ⥤ C).IsLeftAdjoint :=
  TauCeti.rightFuncIdentityArrowAdjunction.isLeftAdjoint

end CategoryTheory
