/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Changing the coefficients of presheafed spaces along a functor

A functor `F : C ⥤ D` induces the functor `F.mapPresheaf : PresheafedSpace C ⥤ PresheafedSpace D`,
which keeps the underlying spaces and continuous maps and composes the presheaves and the maps of
sections with `F`; it also applies `F` to the restricted section maps `Hom.appLE`
(`CategoryTheory.Functor.mapPresheaf_map_appLE`). When `F` is faithful, so is `F.mapPresheaf`: a
morphism of presheafed spaces is its continuous map together with its maps of sections, and `F`
loses no information about the latter. For instance, forgetting the topology on the sections of a
presheaf of topological rings is faithful, so morphisms of such presheafed spaces are determined by
the underlying morphisms of presheafed spaces of rings.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.PresheafedSpace

variable {C D : Type*} [Category* C] [Category* D]

/-- Changing the coefficients of presheafed spaces along a faithful functor is faithful. -/
instance faithful_mapPresheaf (F : C ⥤ D) [F.Faithful] : F.mapPresheaf.Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨fb, fc⟩ := f
    obtain ⟨gb, gc⟩ := g
    obtain rfl : fb = gb := congr(($h).base)
    congr
    ext U
    exact F.map_injective congr(($h).c.app U)

end AlgebraicGeometry.PresheafedSpace

namespace CategoryTheory.Functor

open AlgebraicGeometry TopologicalSpace

universe w v u

/-- Changing coefficients along a functor `F` applies `F` to the restricted section maps. -/
theorem mapPresheaf_map_appLE {C : Type u} [Category.{v} C] {D : Type*} [Category* D] (F : C ⥤ D)
    {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y) {U : Opens Y} {V : Opens X}
    (e : V ≤ (Opens.map f.base).obj U) :
    (F.mapPresheaf.map f).appLE U V e = F.map (f.appLE U V e) :=
  -- `U` and `V` are opens of `F.mapPresheaf.obj Y` and `F.mapPresheaf.obj X` only by
  -- `mapPresheaf_obj_X`, which holds by definition, so `rw` cannot use `mapPresheaf_map_c` here
  (PresheafedSpace.Hom.appLE_def _ _ _ _).trans <| (F.map_comp _ _).symm.trans <|
    congrArg F.map (PresheafedSpace.Hom.appLE_def _ _ _ _).symm

end CategoryTheory.Functor
