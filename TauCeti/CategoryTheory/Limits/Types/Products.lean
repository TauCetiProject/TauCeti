/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Binary products and bijectivity for functors into `Type`

If a functor `F : D ⥤ Type w₁` reflects the binary product of `Y` and `Z`, and two morphisms
`f : X ⟶ Y` and `g : X ⟶ Z` induce a bijection `x ↦ (F.map f x, F.map g x)`, then
`BinaryFan.mk f g` is a limit cone in `D`; consequently, any functor `U : D ⥤ Type w₂` preserving
the binary product of `Y` and `Z` also makes `x ↦ (U.map f x, U.map g x)` bijective.

## Main results

* `CategoryTheory.Functor.bijective_pi_prod_map_of_bijective`: bijectivity of
  `x ↦ (F.map f x, F.map g x)` transfers from a binary-product-reflecting functor `F : D ⥤ Type*`
  to any binary-product-preserving functor `U : D ⥤ Type*`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/PadicComparison/Primitive/TiltProducts.lean` (`Function.Bijective.map_prod`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits

universe u v w₁ w₂

namespace CategoryTheory

/-- If `F : D ⥤ Type w₁` reflects the binary product of `Y` and `Z` and `x ↦ (F.map f x, F.map g x)`
is bijective, then `x ↦ (U.map f x, U.map g x)` is bijective for every functor `U : D ⥤ Type w₂`
that preserves the binary product of `Y` and `Z`. -/
theorem Functor.bijective_pi_prod_map_of_bijective {D : Type u} [Category.{v} D]
    {X Y Z : D} {f : X ⟶ Y} {g : X ⟶ Z}
    (U : D ⥤ Type w₂) [PreservesLimit (pair Y Z) U]
    {F : D ⥤ Type w₁} [ReflectsLimit (pair Y Z) F]
    (hfg : Function.Bijective fun x : F.obj X ↦ (F.map f x, F.map g x)) :
    Function.Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) := by
  let s := BinaryFan.mk f g
  let tF := Types.binaryProductLimit (F.obj Y) (F.obj Z)
  have h_lift : ⇑(tF.lift (s.map F)) = fun x : F.obj X ↦ (F.map f x, F.map g x) :=
    funext fun x ↦ Prod.ext
      (congr($(tF.fac (s.map F) ⟨.left⟩) x))
      (congr($(tF.fac (s.map F) ⟨.right⟩) x))
  have h_iso : IsIso (tF.lift (s.map F)) :=
    (isIso_iff_bijective _).mpr (h_lift.symm ▸ hfg)
  let h_prod : IsLimit s :=
    isLimitOfReflects F ((BinaryFan.isLimitMapConeEquiv (F := F) (s := s)).symm tF.ofPointIso)
  let tU := Types.binaryProductLimit (U.obj Y) (U.obj Z)
  let hU : IsLimit (s.map U) :=
    (BinaryFan.isLimitMapConeEquiv (F := U) (s := s)) (isLimitOfPreserves U h_prod)
  have h_eq : ⇑(hU.conePointUniqueUpToIso tU).toEquiv =
      fun x : U.obj X ↦ (U.map f x, U.map g x) :=
    funext fun x ↦ Prod.ext
      (congr($(hU.conePointUniqueUpToIso_hom_comp tU ⟨.left⟩) x))
      (congr($(hU.conePointUniqueUpToIso_hom_comp tU ⟨.right⟩) x))
  exact h_eq ▸ (hU.conePointUniqueUpToIso tU).toEquiv.bijective

end CategoryTheory
