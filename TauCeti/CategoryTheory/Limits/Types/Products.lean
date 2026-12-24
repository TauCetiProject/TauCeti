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

* `CategoryTheory.Functor.bijective_map_of_isLimit_binaryFan`: a functor `U : D ⥤ Type*`
  preserving the binary product of `Y` and `Z` makes `x ↦ (U.map f x, U.map g x)` bijective
  whenever `BinaryFan.mk f g` is a limit cone.
* `CategoryTheory.Functor.bijective_pi_prod_map_of_bijective`: bijectivity of
  `x ↦ (F.map f x, F.map g x)` transfers from a binary-product-reflecting functor `F : D ⥤ Type*`
  to any binary-product-preserving functor `U : D ⥤ Type*`.
* `CategoryTheory.Functor.bijective_map_prod_fst_prod_snd`: a functor `U : D ⥤ Type*` preserving
  the binary product of `Y` and `Z` makes `x ↦ (U.map prod.fst x, U.map prod.snd x)` a bijection
  from `U.obj (Y ⨯ Z)` to `U.obj Y × U.obj Z`.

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

/-- A functor `U : D ⥤ Type w` preserving the binary product of `Y` and `Z` sends a limit binary
fan `BinaryFan.mk f g` to the product of sets: `x ↦ (U.map f x, U.map g x)` is bijective. -/
theorem Functor.bijective_map_of_isLimit_binaryFan {D : Type u} [Category.{v} D]
    {X Y Z : D} {f : X ⟶ Y} {g : X ⟶ Z} (U : D ⥤ Type w₂) [PreservesLimit (pair Y Z) U]
    (h : IsLimit (BinaryFan.mk f g)) :
    Function.Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) := by
  let tU := Types.binaryProductLimit (U.obj Y) (U.obj Z)
  let hU : IsLimit ((BinaryFan.mk f g).map U) :=
    (BinaryFan.isLimitMapConeEquiv (F := U) (s := _)) (isLimitOfPreserves U h)
  have h_eq : ⇑(hU.conePointUniqueUpToIso tU).toEquiv =
      fun x : U.obj X ↦ (U.map f x, U.map g x) :=
    funext fun x ↦ Prod.ext
      (congr($(hU.conePointUniqueUpToIso_hom_comp tU ⟨.left⟩) x))
      (congr($(hU.conePointUniqueUpToIso_hom_comp tU ⟨.right⟩) x))
  exact h_eq ▸ (hU.conePointUniqueUpToIso tU).toEquiv.bijective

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
  exact U.bijective_map_of_isLimit_binaryFan <|
    isLimitOfReflects F ((BinaryFan.isLimitMapConeEquiv (F := F) (s := s)).symm tF.ofPointIso)

/-- A functor `U : D ⥤ Type w` preserving the binary product of `Y` and `Z` sends it to the product
of sets: `x ↦ (U.map prod.fst x, U.map prod.snd x)` is a bijection from `U.obj (Y ⨯ Z)` to
`U.obj Y × U.obj Z`. -/
theorem Functor.bijective_map_prod_fst_prod_snd {D : Type u} [Category.{v} D] (U : D ⥤ Type w₂)
    (Y Z : D) [HasBinaryProduct Y Z] [PreservesLimit (pair Y Z) U] :
    Function.Bijective fun x : U.obj (Y ⨯ Z) ↦ (U.map prod.fst x, U.map prod.snd x) :=
  U.bijective_map_of_isLimit_binaryFan (prodIsProd Y Z)

end CategoryTheory
