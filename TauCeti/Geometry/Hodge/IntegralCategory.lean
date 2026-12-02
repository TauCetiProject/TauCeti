/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.Geometry.Hodge.Morphism

/-!
# The category of integral pure Hodge structures

This file bundles integral pure Hodge structures of a fixed weight `n` whose lattice and
complexification lie in one universe. Morphisms are the integral Hodge morphisms
`TauCeti.Hodge.HodgeStructure.Hom`: integral linear maps whose complexifications preserve the
Hodge filtration. Unlike `TauCeti.Hodge.PolarizableHodgeStructureCat` and
`TauCeti.Hodge.MixedHodgeStructureCat`, whose morphisms are rational maps, this category keeps
morphisms defined over `ℤ`.

The category is preadditive. Its integral realization is a faithful additive functor to
`ModuleCat ℤ`, and its complex realization is an additive functor to `ModuleCat ℂ`. Operations
on Hodge structures that act on integral morphisms, such as the Tate twist
`TauCeti.Hodge.HodgeStructureCat.tateTwist` in `TauCeti.Geometry.Hodge.Tate.Category`, are
functors out of this category.

## Main declarations

* `TauCeti.Hodge.HodgeStructureCat`: integral pure Hodge structures of weight `n`.
* `TauCeti.Hodge.HodgeStructureCat.integral`: the faithful integral realization.
* `TauCeti.Hodge.HodgeStructureCat.complex`: the complex realization.

## References

The formal construction follows `TauCeti.Geometry.Hodge.Mixed.Category`, in particular
`TauCeti.Hodge.MixedHodgeStructureCat`, with integral rather than rational morphisms. For the
mathematics, see Voisin, *Hodge Theory and Complex Algebraic Geometry I*, §7.1, and Deligne,
*Théorie de Hodge II*, §2.1.
-/

public section

namespace TauCeti.Hodge

open CategoryTheory

universe u

/-- The category of integral pure Hodge structures of weight `n`, with lattice and complex model
in `Type u`.

An object is an abelian group with an abstract complexification and a pure Hodge structure of
weight `n` on it; morphisms are integral Hodge morphisms. As for `TauCeti.Hodge.HodgeStructure`,
no finiteness or freeness is imposed on the lattice. -/
structure HodgeStructureCat (n : ℤ) where
  /-- The integral lattice underlying the Hodge structure. -/
  intCarrier : Type u
  /-- The complex vector space underlying the Hodge structure. -/
  complexCarrier : Type u
  /-- The additive group structure on the integral lattice. -/
  [intAddCommGroup : AddCommGroup intCarrier]
  /-- The additive group structure on the complex carrier. -/
  [complexAddCommGroup : AddCommGroup complexCarrier]
  /-- The complex module structure. -/
  [complexModule : Module ℂ complexCarrier]
  /-- The structure map from the integral lattice to the complex model. -/
  toComplex : intCarrier →ₗ[ℤ] complexCarrier
  /-- The complex model is a base change of the integral lattice. -/
  isBaseChangeComplex : IsBaseChange ℂ toComplex
  /-- The pure Hodge structure on the complexification. -/
  hs : HodgeStructure isBaseChangeComplex n

namespace HodgeStructureCat

attribute [instance] HodgeStructureCat.intAddCommGroup HodgeStructureCat.complexAddCommGroup
  HodgeStructureCat.complexModule

variable {n : ℤ}

/-- Bundle an integral pure Hodge structure as an object of `HodgeStructureCat`. -/
abbrev of {V W : Type u} [AddCommGroup V] [AddCommGroup W] [Module ℂ W] {ι : V →ₗ[ℤ] W}
    (h : IsBaseChange ℂ ι) (hs : HodgeStructure h n) : HodgeStructureCat.{u} n :=
  ⟨V, W, ι, h, hs⟩

/-- The integral lattice underlying an integral pure Hodge structure, as a `ℤ`-module. -/
abbrev lattice (X : HodgeStructureCat.{u} n) : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ X.intCarrier

/-- The complex vector space underlying an integral pure Hodge structure. -/
abbrev complexSpace (X : HodgeStructureCat.{u} n) : ModuleCat.{u} ℂ :=
  ModuleCat.of ℂ X.complexCarrier

noncomputable instance : Category.{u} (HodgeStructureCat.{u} n) where
  Hom X Y := HodgeStructure.Hom X.hs Y.hs
  id X := HodgeStructure.Hom.id X.hs
  comp f g := g.comp f
  id_comp := HodgeStructure.Hom.comp_id
  comp_id := HodgeStructure.Hom.id_comp
  assoc f g h := (HodgeStructure.Hom.comp_assoc h g f).symm

/-- Two categorical morphisms of integral Hodge structures are equal if their integral maps
agree. -/
@[ext]
theorem hom_ext {X Y : HodgeStructureCat.{u} n} {f g : X ⟶ Y}
    (h : f.toIntLinearMap = g.toIntLinearMap) : f = g :=
  HodgeStructure.Hom.ext (LinearMap.congr_fun h)

/-- The identity morphism has the identity integral linear map. -/
@[simp]
theorem id_toIntLinearMap (X : HodgeStructureCat.{u} n) :
    HodgeStructure.Hom.toIntLinearMap (𝟙 X) = LinearMap.id :=
  HodgeStructure.Hom.id_toIntLinearMap

/-- Composition of categorical morphisms is composition of their integral maps. -/
@[simp]
theorem comp_toIntLinearMap {X Y Z : HodgeStructureCat.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HodgeStructure.Hom.toIntLinearMap (f ≫ g) = g.toIntLinearMap ∘ₗ f.toIntLinearMap :=
  HodgeStructure.Hom.comp_toIntLinearMap g f

/-- The identity morphism has the identity complex linear map. -/
@[simp]
theorem id_toLinearMap (X : HodgeStructureCat.{u} n) :
    HodgeStructure.Hom.toLinearMap (𝟙 X) = LinearMap.id :=
  LinearMap.ext fun x ↦ HodgeStructure.Hom.id_apply x

/-- Composition of categorical morphisms is composition of their complex linear maps. -/
@[simp]
theorem comp_toLinearMap {X Y Z : HodgeStructureCat.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HodgeStructure.Hom.toLinearMap (f ≫ g) = g.toLinearMap ∘ₗ f.toLinearMap :=
  LinearMap.ext fun x ↦ HodgeStructure.Hom.comp_apply g f x

noncomputable instance : Preadditive (HodgeStructureCat.{u} n) where
  homGroup X Y := inferInstanceAs (AddCommGroup (HodgeStructure.Hom X.hs Y.hs))
  add_comp _ _ _ f g h := HodgeStructure.Hom.comp_add h f g
  comp_add _ _ _ f g h := HodgeStructure.Hom.add_comp g h f

/-- Addition of categorical morphisms is addition of their integral maps. -/
@[simp]
theorem add_toIntLinearMap {X Y : HodgeStructureCat.{u} n} (f g : X ⟶ Y) :
    HodgeStructure.Hom.toIntLinearMap (f + g) = f.toIntLinearMap + g.toIntLinearMap :=
  rfl

/-- The integral realization of an integral pure Hodge structure and its morphisms. -/
@[expose]
noncomputable def integral : HodgeStructureCat.{u} n ⥤ ModuleCat.{u} ℤ where
  obj X := X.lattice
  map f := ModuleCat.ofHom f.toIntLinearMap
  map_id X := ModuleCat.hom_ext (id_toIntLinearMap X)
  map_comp f g := ModuleCat.hom_ext (comp_toIntLinearMap f g)

/-- The integral realization sends a Hodge structure to its lattice. -/
@[simp]
theorem integral_obj (X : HodgeStructureCat.{u} n) : integral.obj X = X.lattice :=
  (rfl)

/-- The integral realization sends a morphism to its underlying integral linear map. -/
@[simp]
theorem integral_map_hom {X Y : HodgeStructureCat.{u} n} (f : X ⟶ Y) :
    (integral.map f).hom = f.toIntLinearMap :=
  (rfl)

noncomputable instance : (integral (n := n)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

noncomputable instance : (integral (n := n)).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (add_toIntLinearMap f g)

/-- The complex realization of an integral pure Hodge structure and the complexification of its
morphisms. -/
@[expose]
noncomputable def complex : HodgeStructureCat.{u} n ⥤ ModuleCat.{u} ℂ where
  obj X := X.complexSpace
  map f := ModuleCat.ofHom f.toLinearMap
  map_id X := ModuleCat.hom_ext (id_toLinearMap X)
  map_comp f g := ModuleCat.hom_ext (comp_toLinearMap f g)

/-- The complex realization sends a Hodge structure to its complex vector space. -/
@[simp]
theorem complex_obj (X : HodgeStructureCat.{u} n) : complex.obj X = X.complexSpace :=
  (rfl)

/-- The complex realization sends a morphism to its complexification. -/
@[simp]
theorem complex_map_hom {X Y : HodgeStructureCat.{u} n} (f : X ⟶ Y) :
    (complex.map f).hom = f.toLinearMap :=
  (rfl)

noncomputable instance : (complex (n := n)).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x ↦ HodgeStructure.Hom.add_apply f g x)

end HodgeStructureCat

end TauCeti.Hodge
