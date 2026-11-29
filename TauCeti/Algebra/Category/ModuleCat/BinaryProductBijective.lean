module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts


/-!
# Binary product recognition and preservation in `ModuleCat`

A pair of morphisms `f : X ⟶ Y` and `g : X ⟶ Z` in `ModuleCat S` exhibits `X` as a binary product
of `Y` and `Z` precisely when the pairing map `x ↦ (f x, g x)` is bijective. Consequently, any
functor `U : ModuleCat S ⥤ Type*` preserving the binary product of `Y` and `Z` preserves this
bijectivity property.

## Main results

* `ModuleCat.isLimit_binaryFan_of_bijective`: if `x ↦ (f x, g x)` is bijective, then
  `BinaryFan.mk f g` is a limit cone.
* `ModuleCat.bijective_map_prod`: if `x ↦ (f x, g x)` is bijective and `U : ModuleCat S ⥤ Type*`
  preserves the binary product of `Y` and `Z`, then `x ↦ (U.map f x, U.map g x)` is bijective.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Primitive/TiltProducts.lean`
(`Function.Bijective.map_prod`).
-/

public section

namespace ModuleCat

open CategoryTheory Limits

variable {S : Type*} [Ring S] {X Y Z : ModuleCat S} {f : X ⟶ Y} {g : X ⟶ Z}

/-- If `x ↦ (f x, g x)` is bijective for morphisms `f : X ⟶ Y` and `g : X ⟶ Z` in `ModuleCat S`,
then `BinaryFan.mk f g` is a limit cone. -/
noncomputable def isLimit_binaryFan_of_bijective
    (hfg : Function.Bijective fun x : X ↦ (f x, g x)) :
    IsLimit (BinaryFan.mk f g) := by
  have : IsIso ((Y.binaryProductLimitCone Z).isLimit.lift (BinaryFan.mk f g)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hfg
  exact (Y.binaryProductLimitCone Z).isLimit.ofPointIso

/-- If `x ↦ (f x, g x)` is bijective for morphisms `f : X ⟶ Y` and `g : X ⟶ Z` in `ModuleCat S`,
then `x ↦ (U.map f x, U.map g x)` is bijective for every functor `U : ModuleCat S ⥤ Type*`
preserving the binary product of `Y` and `Z`. -/
theorem bijective_map_prod (hfg : Function.Bijective fun x : X ↦ (f x, g x))
    (U : ModuleCat S ⥤ Type*) [PreservesLimit (pair Y Z) U] :
    Function.Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) :=
  ((mapIsLimitOfPreservesOfIsLimit U _ _
      (isLimit_binaryFan_of_bijective hfg)).conePointUniqueUpToIso
    (Types.binaryProductLimit (U.obj Y) (U.obj Z))).toEquiv.bijective

end ModuleCat

end
