/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Basic opens of ringed spaces

For a section `f` of the structure sheaf of a ringed space over an open `U`, Mathlib defines the
open `AlgebraicGeometry.RingedSpace.basicOpen` of the points of `U` at which the germ of `f` is
invertible. This file characterizes it as the largest open contained in `U` on which `f` is
invertible, and compares it with the basic open of the pullback of `f` along a morphism.

## Main results

* `AlgebraicGeometry.RingedSpace.le_basicOpen_iff`: an open `V ⊆ U` lies in the basic open of `f`
  exactly when the restriction of `f` to `V` is invertible.
* `AlgebraicGeometry.RingedSpace.inf_preimage_basicOpen_le_basicOpen_appLE`: where `f` is
  invertible, so is its pullback.
* `AlgebraicGeometry.RingedSpace.inf_preimage_basicOpen_eq_basicOpen_appLE`: the converse, for
  morphisms that are local on stalks, for instance isomorphisms.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe v

-- Mathlib defines `RingedSpace.basicOpen` only for spaces and rings in the same universe
variable {X Y : RingedSpace.{v, v}}

/-- An open `V ⊆ U` lies in the basic open of a section `f` over `U` exactly when the restriction of
`f` to `V` is invertible. -/
theorem le_basicOpen_iff (X : RingedSpace.{v, v}) {U V : Opens X} (hVU : V ≤ U)
    (f : X.presheaf.obj (op U)) :
    V ≤ X.basicOpen f ↔ IsUnit (X.presheaf.map (homOfLE hVU).op f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (X.isUnit_res_basicOpen f).map (X.presheaf.map (homOfLE h).op).hom
    rwa [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at this
  · rw [← X.basicOpen_of_isUnit h, X.basicOpen_res]
    exact inf_le_right

/-- For an open `V ⊆ g⁻¹ U`, the part in `V` of the preimage of the basic open of `f` lies in the
basic open of the pullback of `f` to `V`. It can be smaller, as a morphism of ringed spaces need not
be local on stalks. -/
theorem inf_preimage_basicOpen_le_basicOpen_appLE (g : X ⟶ Y) {U : Opens Y} {V : Opens X}
    (hVU : V ≤ (Opens.map g.hom.base).obj U) (f : Y.presheaf.obj (op U)) :
    V ⊓ (Opens.map g.hom.base).obj (Y.basicOpen f) ≤ X.basicOpen (g.hom.appLE U V hVU f) := by
  rw [X.le_basicOpen_iff inf_le_left]
  have := (Y.isUnit_res_basicOpen f).map
    (g.hom.appLE _ (V ⊓ (Opens.map g.hom.base).obj (Y.basicOpen f)) inf_le_right).hom
  rwa [← CommRingCat.comp_apply, PresheafedSpace.Hom.map_appLE,
    ← PresheafedSpace.Hom.appLE_map _ hVU (homOfLE inf_le_left).op] at this

/-- For a morphism `g` that is local on stalks and an open `V ⊆ g⁻¹ U`, the part in `V` of the
preimage of the basic open of `f` is the basic open of the pullback of `f` to `V`. -/
theorem inf_preimage_basicOpen_eq_basicOpen_appLE (g : X ⟶ Y)
    [∀ x, IsLocalHom (g.hom.stalkMap x).hom] {U : Opens Y} {V : Opens X}
    (hVU : V ≤ (Opens.map g.hom.base).obj U) (f : Y.presheaf.obj (op U)) :
    V ⊓ (Opens.map g.hom.base).obj (Y.basicOpen f) = X.basicOpen (g.hom.appLE U V hVU f) := by
  refine le_antisymm (inf_preimage_basicOpen_le_basicOpen_appLE g hVU f) fun x hx ↦ ?_
  have hxV := X.basicOpen_le _ hx
  refine ⟨hxV, (Y.mem_basicOpen f _ (hVU hxV)).mpr ?_⟩
  refine (isUnit_map_iff (g.hom.stalkMap x).hom _).mp ?_
  have h := (X.mem_basicOpen _ _ hxV).mp hx
  rw [PresheafedSpace.Hom.appLE_def, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply] at h
  exact (PresheafedSpace.stalkMap_germ_apply g.hom U x (hVU hxV) f).symm ▸ h

end AlgebraicGeometry.RingedSpace
