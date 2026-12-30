/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Lax monoidal functors on categories of bimodule objects

A lax monoidal functor `F : C ⥤ D` sends a bimodule over monoid objects `A` and `B` of `C` to a
bimodule over the monoid objects `F.mapMon.obj A` and `F.mapMon.obj B` of `D`: both actions are
composed with the tensorator of `F`. This file bundles the construction as a functor
`F.mapBimod A B : Bimod A B ⥤ Bimod (F.mapMon.obj A) (F.mapMon.obj B)`, as
`CategoryTheory.Functor.mapMon` does for monoid objects.

## Main declarations

* `CategoryTheory.Functor.mapBimod`: the functor on bimodules, which is faithful when `F` is.

## References

* The construction follows `CategoryTheory.Functor.mapMon` in Mathlib.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MonoidalCategory LaxMonoidal
open scoped MonObj Obj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] (A B : Mon C)

/-! The bimodule axioms for the images of the actions. The monoid object `F.mapMon.obj A` is
`F.obj A.X` by definition; the axioms are stated here for `F.obj A.X`, to which the naturality of
the tensorator applies. -/

section Actions

variable {F A B} (M : Bimod A B)

private theorem one_mapActLeft :
    η[F.obj A.X] ▷ F.obj M.X ≫ LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft =
      (λ_ (F.obj M.X)).hom := by
  simp [← F.map_comp]

private theorem mapActLeft_assoc :
    μ[F.obj A.X] ▷ F.obj M.X ≫ LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft =
      (α_ (F.obj A.X) (F.obj A.X) (F.obj M.X)).hom ≫
        F.obj A.X ◁ (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ≫
          LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft := by
  simp only [obj.μ_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, Bimod.left_assoc]
  simp

private theorem mapActRight_one :
    F.obj M.X ◁ η[F.obj B.X] ≫ LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
      (ρ_ (F.obj M.X)).hom := by
  simp [← F.map_comp]

private theorem mapActRight_assoc :
    F.obj M.X ◁ μ[F.obj B.X] ≫ LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
      (α_ (F.obj M.X) (F.obj B.X) (F.obj B.X)).inv ≫
        (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ▷ F.obj B.X ≫
          LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight := by
  simp only [obj.μ_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, Bimod.right_assoc]
  simp

private theorem mapAct_middle_assoc :
    (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ▷ F.obj B.X ≫
        LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
      (α_ (F.obj A.X) (F.obj M.X) (F.obj B.X)).hom ≫
        F.obj A.X ◁ (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ≫
          LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, Bimod.middle_assoc]
  simp

variable {M} {N : Bimod A B} (f : M ⟶ N)

private theorem mapActLeft_comp_map :
    (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ≫ F.map f.hom =
      F.obj A.X ◁ F.map f.hom ≫ LaxMonoidal.μ F A.X N.X ≫ F.map N.actLeft := by
  rw [Category.assoc, ← F.map_comp, f.left_act_hom, F.map_comp, μ_natural_right_assoc]

private theorem mapActRight_comp_map :
    (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ≫ F.map f.hom =
      F.map f.hom ▷ F.obj B.X ≫ LaxMonoidal.μ F N.X B.X ≫ F.map N.actRight := by
  rw [Category.assoc, ← F.map_comp, f.right_act_hom, F.map_comp, μ_natural_left_assoc]

end Actions

/-- A lax monoidal functor `F` sends `A`-`B`-bimodules to bimodules over the images of `A` and `B`.
The actions on `F.obj M.X` are the tensorator followed by the images of the actions on `M.X`. -/
@[expose, simps]
def mapBimod : Bimod A B ⥤ Bimod (F.mapMon.obj A) (F.mapMon.obj B) where
  obj M :=
    { X := F.obj M.X
      actLeft := LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft
      one_actLeft := by exact one_mapActLeft M
      left_assoc := by exact mapActLeft_assoc M
      actRight := LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight
      actRight_one := by exact mapActRight_one M
      right_assoc := by exact mapActRight_assoc M
      middle_assoc := by exact mapAct_middle_assoc M }
  map f :=
    { hom := F.map f.hom
      left_act_hom := by exact mapActLeft_comp_map f
      right_act_hom := by exact mapActRight_comp_map f }

instance [F.Faithful] : (F.mapBimod A B).Faithful where
  map_injective h := Bimod.hom_ext _ _ (F.map_injective (congrArg Bimod.Hom.hom h))

end CategoryTheory.Functor
