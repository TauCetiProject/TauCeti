/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod
import TauCeti.CategoryTheory.Monoidal.Mod.Bimodule
import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.OneSided
import TauCeti.CategoryTheory.Monoidal.Opposite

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

* The construction follows `CategoryTheory.Functor.mapMon` in Mathlib and
  `CategoryTheory.Functor.mapMod`, with `CategoryTheory.Functor.modObjObj`, in
  `TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic`. The axioms for each of the two actions are
  deduced from the latter, for the right action in the monoidal opposite.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MonoidalCategory MonoidalOpposite LaxMonoidal
open scoped _root_.CategoryTheory.MonObj Obj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] (A B : Mon C)

section Actions

variable {F A B} (M : Bimod A B)

/-- The left module of the image of `M`: the image of the left module underlying `M`. -/
private abbrev mapLeft : Mod D (F.obj A.X) :=
  (Bimod.toLeftMod A B ⋙ F.mapMod A.X).obj M

/-- The right module of the image of `M`, as a left module in the monoidal opposite: the image of
the right module underlying `M`. -/
private abbrev mapRight : Mod Dᴹᵒᵖ (F.opMop.obj (mop B.X)) :=
  (Bimod.toRightMod A B ⋙ F.opMop.mapMod (mop B.X)).obj M

private theorem mapLeft_smul :
    (mapLeft (F := F) M).mod.smul = LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft :=
  F.mapMod_obj_smul A.X ((Bimod.toLeftMod A B).obj M)

/-
The right action is handled in the monoidal opposite. There the image of `M.X` is `mop (F.obj M.X)`
and the image of `B.X` is the monoid `mop (F.obj B.X)`, whose unit and multiplication are the
opposites of those of `F.obj B.X`. Both identifications hold by unfolding `F.opMop` and the monoid
structures, and the objects occur in the types of all morphisms involved, so `rw` and `simp` cannot
make them. Below they are made once in each lemma, by the stated type of the first `have`; the rest
uses the lemmas on `mop`.
-/

/-- The tensorator of `F.opMop` is that of `F` in the opposite order. -/
private theorem mapRight_smul :
    (mapRight (F := F) M).mod.smul = (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight).mop :=
  F.opMop.mapMod_obj_smul (mop B.X) ((Bimod.toRightMod A B).obj M)

/-- The images of the two actions of a bimodule are compatible. -/
private theorem mapAct_middle_assoc :
    (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ▷ F.obj B.X ≫
        LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
      (α_ (F.obj A.X) (F.obj M.X) (F.obj B.X)).hom ≫
        F.obj A.X ◁ (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ≫
          LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, Bimod.middle_assoc]
  simp

private theorem one_mapActLeft :
    η[F.obj A.X] ▷ F.obj M.X ≫ LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft =
      (λ_ (F.obj M.X)).hom :=
  mapLeft_smul (F := F) M ▸ (mapLeft (F := F) M).mod.one_smul

private theorem mapActLeft_assoc :
    μ[F.obj A.X] ▷ F.obj M.X ≫ LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft =
      (α_ (F.obj A.X) (F.obj A.X) (F.obj M.X)).hom ≫
        F.obj A.X ◁ (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ≫
          LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft :=
  mapLeft_smul (F := F) M ▸ (mapLeft (F := F) M).mod.mul_smul

private theorem mapActRight_one :
    F.obj M.X ◁ η[F.obj B.X] ≫ LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
      (ρ_ (F.obj M.X)).hom := by
  have h : η[F.obj B.X].mop ▷ mop (F.obj M.X) ≫ (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight).mop =
      (λ_ (mop (F.obj M.X))).hom :=
    mapRight_smul (F := F) M ▸ (mapRight (F := F) M).mod.one_smul
  apply Quiver.Hom.mop_inj
  rw [mop_comp, mop_whiskerLeft, h, mop_hom_rightUnitor]

private theorem mapActRight_assoc :
    F.obj M.X ◁ μ[F.obj B.X] ≫ LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
      (α_ (F.obj M.X) (F.obj B.X) (F.obj B.X)).inv ≫
        (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ▷ F.obj B.X ≫
          LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight := by
  have h : μ[F.obj B.X].mop ▷ mop (F.obj M.X) ≫ (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight).mop =
      (α_ (mop (F.obj B.X)) (mop (F.obj B.X)) (mop (F.obj M.X))).hom ≫
        mop (F.obj B.X) ◁ (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight).mop ≫
          (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight).mop :=
    mapRight_smul (F := F) M ▸ (mapRight (F := F) M).mod.mul_smul
  apply Quiver.Hom.mop_inj
  rw [mop_comp, mop_whiskerLeft, h, mop_comp (f := (α_ _ _ _).inv), mop_inv_associator,
    mop_comp (f := _ ▷ F.obj B.X), mop_whiskerRight]

variable {M} {N : Bimod A B} (f : M ⟶ N)

private theorem mapActLeft_comp_map :
    (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ≫ F.map f.hom =
      F.obj A.X ◁ F.map f.hom ≫ LaxMonoidal.μ F A.X N.X ≫ F.map N.actLeft := by
  have h := ((Bimod.toLeftMod A B ⋙ F.mapMod A.X).map f).isModHom.smul_hom
  rw [mapLeft_smul M, mapLeft_smul N] at h
  exact h

private theorem mapActRight_comp_map :
    (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ≫ F.map f.hom =
      F.map f.hom ▷ F.obj B.X ≫ LaxMonoidal.μ F N.X B.X ≫ F.map N.actRight := by
  have h : (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight).mop ≫ (F.map f.hom).mop =
      mop (F.obj B.X) ◁ (F.map f.hom).mop ≫
        (LaxMonoidal.μ F N.X B.X ≫ F.map N.actRight).mop := by
    have h := ((Bimod.toRightMod A B ⋙ F.opMop.mapMod (mop B.X)).map f).isModHom.smul_hom
    rwa [mapRight_smul M, mapRight_smul N] at h
  apply Quiver.Hom.mop_inj
  rw [mop_comp, h, mop_comp (f := F.map f.hom ▷ F.obj B.X), mop_whiskerRight]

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
