/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Products and bijectivity for functors into `Type`

If a functor `F : D ⥤ Type w₁` reflects the binary product of `Y` and `Z`, and two morphisms
`f : X ⟶ Y` and `g : X ⟶ Z` induce a bijection `x ↦ (F.map f x, F.map g x)`, then
`BinaryFan.mk f g` is a limit cone in `D`; consequently, any functor `U : D ⥤ Type w₂` preserving
the binary product of `Y` and `Z` also makes `x ↦ (U.map f x, U.map g x)` bijective. The same holds
for a family of morphisms `f j : X ⟶ P j` indexed by an arbitrary type, with the product of the
family `P`.

## Main results

* `CategoryTheory.Functor.bijective_map_of_isLimit_binaryFan`: a functor `U : D ⥤ Type*`
  preserving the binary product of `Y` and `Z` makes `x ↦ (U.map f x, U.map g x)` bijective
  whenever `BinaryFan.mk f g` is a limit cone.
* `CategoryTheory.Functor.bijective_map_of_isLimit_fan`: a functor `U : D ⥤ Type*` preserving the
  product of a family makes `x ↦ (j ↦ U.map (c.proj j) x)` bijective for every limit fan `c`.
* `CategoryTheory.Functor.bijective_map_op_sigma_ι`: a contravariant functor to types which takes
  the coproduct `∐ A` to a product identifies `F(∐ A)` with the families of elements of the
  `F(A j)`.
* `CategoryTheory.Functor.bijective_pi_prod_map_of_bijective`: bijectivity of
  `x ↦ (F.map f x, F.map g x)` transfers from a binary-product-reflecting functor `F : D ⥤ Type*`
  to any binary-product-preserving functor `U : D ⥤ Type*`.
* `CategoryTheory.Functor.bijective_map_prod_fst_prod_snd`: a functor `U : D ⥤ Type*` preserving
  the binary product of `Y` and `Z` makes `x ↦ (U.map prod.fst x, U.map prod.snd x)` a bijection
  from `U.obj (Y ⨯ Z)` to `U.obj Y × U.obj Z`.
* `CategoryTheory.Functor.bijective_map_op_coprod_inl_coprod_inr`: a contravariant functor to types
  which takes the binary coproduct `X ⨿ Y` to a product identifies `F(X ⨿ Y)` with `F(X) × F(Y)`.
* `CategoryTheory.Functor.bijective_pi_map_of_bijective`: bijectivity of `x ↦ (j ↦ F.map (f j) x)`
  transfers from a functor `F` reflecting the product of a family to any functor `U` preserving it.
* `CategoryTheory.Limits.Types.nonempty_isLimit_fan_iff_bijective`: a fan of types is a limit if
  and only if its projections identify its point with the type of families.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/PadicComparison/Primitive/TiltProducts.lean` (`Function.Bijective.map_prod`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits Opposite

universe t u v w₁ w₂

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

/-- A fan of types is a limit if and only if its projections `x ↦ (j ↦ c.proj j x)` identify its
point with the type of families. -/
theorem Limits.Types.nonempty_isLimit_fan_iff_bijective {J : Type t} {P : J → Type w₁} (c : Fan P) :
    Nonempty (IsLimit c) ↔ Function.Bijective fun (x : c.pt) j ↦ c.proj j x := by
  rw [Types.isLimit_iff, Function.bijective_iff_existsUnique]
  refine ⟨fun h y ↦ ?_, fun h s _ ↦ ?_⟩
  · have hy : (fun j : Discrete J ↦ y j.as) ∈ (Discrete.functor P).sections := by
      rintro ⟨j⟩ ⟨_⟩ ⟨⟨rfl⟩⟩
      simp
    simpa only [Discrete.forall, funext_iff, Fan.proj] using h _ hy
  · simpa only [Discrete.forall, funext_iff, Fan.proj] using h fun j ↦ s ⟨j⟩

/-- A functor `U : D ⥤ Type w` preserving the product of the family `P` sends a limit fan `c` to the
product of sets: `x ↦ (j ↦ U.map (c.proj j) x)` is bijective. -/
theorem Functor.bijective_map_of_isLimit_fan {D : Type u} [Category.{v} D] {J : Type t}
    {P : J → D} {c : Fan P} (U : D ⥤ Type w₂) [PreservesLimit (Discrete.functor P) U]
    (h : IsLimit c) : Function.Bijective fun (x : U.obj c.pt) j ↦ U.map (c.proj j) x :=
  (Types.nonempty_isLimit_fan_iff_bijective (Fan.mk (U.obj c.pt) fun j ↦ U.map (c.proj j))).1
    ⟨isLimitMapConeFanMkEquiv U P c.proj
      (isLimitOfPreserves U (h.ofIsoLimit (Fan.ext (Iso.refl _))))⟩

/-- A contravariant functor to types which preserves the product of a family in the opposite
category sends the coproduct `∐ A` to the product of sets: `x ↦ (j ↦ F.map (Sigma.ι A j).op x)` is a
bijection from `F(∐ A)` to the families of elements of the `F(A j)`. -/
theorem Functor.bijective_map_op_sigma_ι {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w₂)
    {J : Type t} (A : J → C) [HasCoproduct A] [PreservesLimit (Discrete.functor (op <| A ·)) F] :
    Function.Bijective fun (x : F.obj (op (∐ A))) j ↦ F.map (Sigma.ι A j).op x :=
  F.bijective_map_of_isLimit_fan (Cofan.IsColimit.op (coproductIsCoproduct A))

/-- Let `f j : X ⟶ P j` be a family of morphisms. If `F : D ⥤ Type w₁` reflects the product of the
family `P` and `x ↦ (j ↦ F.map (f j) x)` is bijective, then `x ↦ (j ↦ U.map (f j) x)` is bijective
for every functor `U : D ⥤ Type w₂` that preserves the product of the family `P`. -/
theorem Functor.bijective_pi_map_of_bijective {D : Type u} [Category.{v} D] {J : Type t}
    {X : D} {P : J → D} {f : ∀ j, X ⟶ P j}
    (U : D ⥤ Type w₂) [PreservesLimit (Discrete.functor P) U]
    {F : D ⥤ Type w₁} [ReflectsLimit (Discrete.functor P) F]
    (hf : Function.Bijective fun (x : F.obj X) j ↦ F.map (f j) x) :
    Function.Bijective fun (x : U.obj X) j ↦ U.map (f j) x := by
  obtain ⟨hF⟩ := (Types.nonempty_isLimit_fan_iff_bijective
    (Fan.mk (F.obj X) fun j ↦ F.map (f j))).mpr hf
  exact U.bijective_map_of_isLimit_fan (isLimitOfIsLimitFanMkObj F P f hF)

/-- If `F : D ⥤ Type w₁` reflects the binary product of `Y` and `Z` and `x ↦ (F.map f x, F.map g x)`
is bijective, then `x ↦ (U.map f x, U.map g x)` is bijective for every functor `U : D ⥤ Type w₂`
that preserves the binary product of `Y` and `Z`. This is the case of a family indexed by
`WalkingPair` of `Functor.bijective_pi_map_of_bijective`. -/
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

/-- A contravariant functor to types which takes the binary coproduct of `X` and `Y` to a product
sends it to the product of sets: `w ↦ (F.map coprod.inl.op w, F.map coprod.inr.op w)` is a bijection
from `F(X ⨿ Y)` to `F(X) × F(Y)`. In particular two elements of `F(X)` and `F(Y)` have a common
extension to `X ⨿ Y`. -/
theorem Functor.bijective_map_op_coprod_inl_coprod_inr {C : Type u} [Category.{v} C]
    (F : Cᵒᵖ ⥤ Type w₂) (X Y : C) [HasBinaryCoproduct X Y] [PreservesLimit (pair (op X) (op Y)) F] :
    Function.Bijective fun w : F.obj (op (X ⨿ Y)) ↦
      (F.map (coprod.inl : X ⟶ X ⨿ Y).op w, F.map (coprod.inr : Y ⟶ X ⨿ Y).op w) :=
  F.bijective_map_of_isLimit_binaryFan
    (BinaryCofan.IsColimit.op (c := BinaryCofan.mk coprod.inl coprod.inr) (coprodIsCoprod X Y))

end CategoryTheory
