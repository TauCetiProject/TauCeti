/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Functors between a category and `AsSmall`

Composing `AsSmall.up : C ⥤ AsSmall.{w} C` with `AsSmall.down` is strictly the identity functor
`𝟭 C` (`CategoryTheory.AsSmall.up_comp_down`), so conjugating a functor `F : C ⥤ D` by
`AsSmall.down` and `AsSmall.up` gives a functor `AsSmall C ⥤ AsSmall D` which commutes strictly
with `F` (`CategoryTheory.AsSmall.up_comp_down_comp_comp_up`,
`CategoryTheory.AsSmall.down_comp_comp_up_comp_down`), and it is strictly undone by `AsSmall.up` and
`AsSmall.down` (`CategoryTheory.AsSmall.up_comp_down_comp_up_comp_down`). On a product `C × D`,
lifting both factors and lowering them again, in either order, is strictly the identity
(`CategoryTheory.AsSmall.prod_up_comp_prod_down`, `CategoryTheory.AsSmall.prod_down_comp_prod_up`),
with independent lift universes for the two factors.

Both `AsSmall.up` and `AsSmall.down` are equivalences of categories, as the two functors of
`AsSmall.equiv` (`CategoryTheory.AsSmall.isEquivalence_up`,
`CategoryTheory.AsSmall.isEquivalence_down`).
-/

public section

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

namespace CategoryTheory.AsSmall

/-- The functor `AsSmall.up : C ⥤ AsSmall.{w} C` is an equivalence of categories. -/
instance isEquivalence_up (C : Type u) [Category.{v} C] :
    (AsSmall.up : C ⥤ AsSmall.{w} C).IsEquivalence :=
  AsSmall.equiv.isEquivalence_functor

/-- The functor `AsSmall.down : AsSmall.{w} C ⥤ C` is an equivalence of categories. -/
instance isEquivalence_down (C : Type u) [Category.{v} C] :
    (AsSmall.down : AsSmall.{w} C ⥤ C).IsEquivalence :=
  AsSmall.equiv.isEquivalence_inverse

/-- Composing `AsSmall.up : C ⥤ AsSmall.{w} C` with `AsSmall.down` is strictly the identity
functor `𝟭 C`. -/
lemma up_comp_down (C : Type u) [Category.{v} C] :
    (AsSmall.up : C ⥤ AsSmall.{w} C) ⋙ AsSmall.down = 𝟭 C :=
  rfl

/-- The conjugate of a functor `F : C ⥤ D` by `AsSmall.down` and `AsSmall.up` forms a strictly
commuting square with `F` and the functors `AsSmall.up`. -/
lemma up_comp_down_comp_comp_up {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    AsSmall.up ⋙ (AsSmall.down ⋙ F ⋙ AsSmall.up : AsSmall.{w₁} C ⥤ AsSmall.{w₂} D) =
      F ⋙ AsSmall.up := by
  rw [← Functor.assoc, up_comp_down, Functor.id_comp]

/-- The conjugate of a functor `F : C ⥤ D` by `AsSmall.down` and `AsSmall.up` forms a strictly
commuting square with `F` and the functors `AsSmall.down`. -/
lemma down_comp_comp_up_comp_down {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    (AsSmall.down ⋙ F ⋙ AsSmall.up : AsSmall.{w₁} C ⥤ AsSmall.{w₂} D) ⋙ AsSmall.down =
      AsSmall.down ⋙ F := by
  rw [Functor.assoc, Functor.assoc, up_comp_down, Functor.comp_id]

/-- Conjugating a functor `F : C ⥤ D` by `AsSmall.down` and `AsSmall.up` and undoing the
conjugation with `AsSmall.up` and `AsSmall.down` recovers `F`. -/
lemma up_comp_down_comp_up_comp_down {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    (AsSmall.up ⋙
      (AsSmall.down (C := C) ⋙ F ⋙ AsSmall.up : AsSmall.{w₁} C ⥤ AsSmall.{w₂} D)) ⋙
      AsSmall.down = F := by
  rw [up_comp_down_comp_comp_up, Functor.assoc, up_comp_down, Functor.comp_id]

/-- Lifting both factors of `C × D` with `AsSmall.up` and lowering them again with `AsSmall.down`
is strictly the identity functor of `C × D`. -/
lemma prod_up_comp_prod_down (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    (AsSmall.up : C ⥤ AsSmall.{w₁} C).prod (AsSmall.up : D ⥤ AsSmall.{w₂} D) ⋙
      AsSmall.down.prod AsSmall.down = 𝟭 (C × D) :=
  rfl

/-- Lowering both factors of `AsSmall C × AsSmall D` with `AsSmall.down` and lifting them again
with `AsSmall.up` is strictly the identity functor. -/
lemma prod_down_comp_prod_up (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    (AsSmall.down : AsSmall.{w₁} C ⥤ C).prod (AsSmall.down : AsSmall.{w₂} D ⥤ D) ⋙
      (AsSmall.up : C ⥤ AsSmall.{w₁} C).prod (AsSmall.up : D ⥤ AsSmall.{w₂} D) = 𝟭 _ :=
  rfl

end CategoryTheory.AsSmall
