/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Stalk

/-!
# Sheaves of modules on locally ringed spaces

An `𝒪_X`-module on a locally ringed space `X` is a sheaf of modules over its structure sheaf
(`AlgebraicGeometry.LocallyRingedSpace.Modules`). A morphism `f : X ⟶ Y` of locally ringed spaces
gives a morphism of sheaves of rings `𝒪_Y → f_* 𝒪_X`
(`AlgebraicGeometry.LocallyRingedSpace.Hom.toRingCatSheafHom`), along which Mathlib's
`SheafOfModules.pushforward` and `SheafOfModules.pullback` are the direct and the inverse image of
modules. Its stalk maps are those of `f`
(`AlgebraicGeometry.LocallyRingedSpace.Hom.ringStalkMap_toRingCatSheafHom`), so the results of
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback` on morphisms of ringed spaces apply to `f`.
-/

public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

/-- The structure sheaf of a locally ringed space, as a sheaf of (not necessarily commutative)
rings, the coefficients of sheaves of modules. -/
abbrev ringCatSheaf (X : LocallyRingedSpace.{u}) : TopCat.Sheaf RingCat.{u} X.carrier :=
  TauCeti.SheafOfModules.ringCatSheaf X.sheaf

/-- The abelian category of `𝒪_X`-modules on a locally ringed space `X`: sheaves of modules over
its structure sheaf. -/
abbrev Modules (X : LocallyRingedSpace.{u}) : Type (u + 1) :=
  SheafOfModules.{u} X.ringCatSheaf

namespace Hom

variable {X Y : LocallyRingedSpace.{u}}

/-- The morphism of sheaves of rings `𝒪_Y → f_* 𝒪_X` of a morphism `f : X ⟶ Y` of locally ringed
spaces: on an open `U` of `Y` it is the ring homomorphism `𝒪_Y(U) → 𝒪_X(f⁻¹ U)` of `f`. -/
@[expose] def toRingCatSheafHom (f : X ⟶ Y) :
    Y.ringCatSheaf ⟶ ((Opens.map f.base).sheafPushforwardContinuous _ _ _).obj X.ringCatSheaf where
  hom := Functor.whiskerRight f.c _

@[simp]
theorem toRingCatSheafHom_hom_app (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ) :
    (toRingCatSheafHom f).hom.app U = (forget₂ CommRingCat RingCat).map (f.c.app U) :=
  (rfl)

/-- The stalk maps of a morphism of locally ringed spaces, viewed as a morphism of ringed spaces
through `toRingCatSheafHom`, are its stalk maps. -/
@[simp]
theorem ringStalkMap_toRingCatSheafHom (f : X ⟶ Y) (x : X) :
    TauCeti.SheafOfModules.ringStalkMap (toRingCatSheafHom f) x = f.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  ext r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, TauCeti.SheafOfModules.ringStalkMap_germ,
    toRingCatSheafHom_hom_app]
  exact (stalkMap_germ_apply f U x hx r).symm

end Hom

end AlgebraicGeometry.LocallyRingedSpace
