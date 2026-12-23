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
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Products and bijectivity for functors into `Type`

If a functor `F : D ⥤ Type w₁` reflects the binary product of `Y` and `Z`, and two morphisms
`f : X ⟶ Y` and `g : X ⟶ Z` induce a bijection `x ↦ (F.map f x, F.map g x)`, then
`BinaryFan.mk f g` is a limit cone in `D`; consequently, any functor `U : D ⥤ Type w₂` preserving
the binary product of `Y` and `Z` also makes `x ↦ (U.map f x, U.map g x)` bijective. The same holds
for a family of morphisms `f j : X ⟶ P j` indexed by an arbitrary type, with the product of the
family `P`.

## Main results

* `CategoryTheory.Functor.bijective_pi_prod_map_of_bijective`: bijectivity of
  `x ↦ (F.map f x, F.map g x)` transfers from a binary-product-reflecting functor `F : D ⥤ Type*`
  to any binary-product-preserving functor `U : D ⥤ Type*`.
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

open CategoryTheory Limits

universe t u v w₁ w₂

namespace CategoryTheory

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
  exact (Types.nonempty_isLimit_fan_iff_bijective (Fan.mk (U.obj X) fun j ↦ U.map (f j))).mp
    ⟨isLimitFanMkObjOfIsLimit U P f (isLimitOfIsLimitFanMkObj F P f hF)⟩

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
  let P (j : WalkingPair) : D := WalkingPair.casesOn j Y Z
  let k (j : WalkingPair) : X ⟶ P j := WalkingPair.casesOn j f g
  -- `pair Y Z` is by definition the discrete functor of the family `P`.
  have : PreservesLimit (Discrete.functor P) U := ‹PreservesLimit (pair Y Z) U›
  have : ReflectsLimit (Discrete.functor P) F := ‹ReflectsLimit (pair Y Z) F›
  -- Pairs are families indexed by `WalkingPair`.
  have hF : Function.Bijective fun (x : F.obj X) j ↦ F.map (k j) x :=
    ⟨fun _ _ h ↦ hfg.1 (Prod.ext (congrFun h .left) (congrFun h .right)),
      fun y ↦ (hfg.2 (y .left, y .right)).imp fun _ hy ↦
        funext fun | .left => (Prod.ext_iff.1 hy).1 | .right => (Prod.ext_iff.1 hy).2⟩
  have hU := U.bijective_pi_map_of_bijective hF
  exact ⟨fun _ _ h ↦ hU.1 (funext fun
      | .left => (Prod.ext_iff.1 h).1
      | .right => (Prod.ext_iff.1 h).2),
    fun y ↦ (hU.2 fun | .left => y.1 | .right => y.2).imp fun _ hy ↦
      Prod.ext (congrFun hy .left) (congrFun hy .right)⟩

end CategoryTheory
