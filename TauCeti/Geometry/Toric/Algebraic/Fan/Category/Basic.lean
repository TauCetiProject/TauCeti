/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic

/-!
# The category of finite toric fans

`TauCeti.Toric.FanCat` bundles a finite fan together with its integral lattice, its ambient real
vector space and the lattice map, so that fans and fan morphisms form a category.

This is not the category of cones of a single fan, which is the face poset `Φ.cones` used to index
the affine charts of a toric realization.

## Main definitions and results

* `TauCeti.Toric.FanCat`: the bundled category, with object constructor `FanCat.of`.
* `TauCeti.Toric.FanCat.Hom.hom` and `TauCeti.Toric.FanCat.ofHom`: conversions between categorical
  morphisms and fan morphisms, with `hom_id`, `hom_comp`, `hom_ofHom`, `ofHom_hom` and `hom_ext`.
* `TauCeti.Toric.FanCat.forgetLattice`: the faithful functor to abelian groups taking a fan to its
  integral lattice.

## Implementation notes

The lattice and the ambient space of an object of `FanCat.{u, v}` live in the universes `u` and
`v`, as in the fan scheme API, which allows a small lattice in an ambient space of any universe.

No `ConcreteCategory` instance is provided. The faithful functor `FanCat.forgetLattice` records
the underlying additive maps of the integral lattices.

## References

Fan morphisms follow §1.4 of W. Fulton, *Introduction to Toric Varieties*, and §3.3 of D. Cox,
J. Little and H. Schenck, *Toric Varieties*. The bundled morphism API follows
`TauCeti.Algebra.Category.LieAlgCat.Basic`.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.Toric

/-- A finite fan, bundled with its integral lattice `N`, its ambient real vector space `V` and the
lattice map `i : N →+ V`. -/
structure FanCat where
  /-- The integral lattice. -/
  N : Type u
  /-- The ambient real vector space. -/
  V : Type v
  /-- The additive group structure on the integral lattice. -/
  [addCommGroupN : AddCommGroup N]
  /-- The additive group structure on the ambient space. -/
  [addCommGroupV : AddCommGroup V]
  /-- The real vector space structure on the ambient space. -/
  [moduleV : Module ℝ V]
  /-- The map of integral vectors into the ambient space. -/
  i : N →+ V
  /-- The underlying fan. -/
  fan : Fan i

attribute [instance] FanCat.addCommGroupN FanCat.addCommGroupV FanCat.moduleV

namespace FanCat

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Bundle a finite fan as an object of `FanCat`. -/
abbrev of (Φ : Fan i) : FanCat.{u, v} := ⟨N, V, i, Φ⟩

/-- A morphism of bundled fans. -/
@[ext]
structure Hom (X Y : FanCat.{u, v}) where
  /-- The underlying fan morphism. Use `Hom.hom` to access it. -/
  hom' : FanHom X.fan Y.fan

instance : Category FanCat.{u, v} where
  Hom X Y := Hom X Y
  id X := ⟨FanHom.id X.fan⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

variable {X Y Z : FanCat.{u, v}}

/-- The fan morphism underlying a categorical morphism. -/
@[expose] def Hom.hom (f : X ⟶ Y) : FanHom X.fan Y.fan := Hom.hom' f

/-- Regard a fan morphism as a categorical morphism. -/
@[expose] def ofHom (f : FanHom X.fan Y.fan) : X ⟶ Y := ⟨f⟩

/-- The underlying fan morphism of the identity is the identity. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = FanHom.id X.fan := (rfl)

/-- The underlying fan morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Constructing a categorical morphism preserves its underlying fan morphism. -/
@[simp]
theorem hom_ofHom (f : FanHom X.fan Y.fan) : (ofHom f).hom = f := (rfl)

/-- A categorical morphism is recovered from its underlying fan morphism. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := (rfl)

/-- Converting the identity fan morphism gives the identity categorical morphism. -/
@[simp]
theorem ofHom_id : ofHom (FanHom.id X.fan) = 𝟙 X := (rfl)

/-- Converting a composite fan morphism gives the composite categorical morphism. -/
@[simp]
theorem ofHom_comp (f : FanHom X.fan Y.fan) (g : FanHom Y.fan Z.fan) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := (rfl)

/-- Categorical morphisms of fans are equal if their underlying fan morphisms agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The functor taking a fan to its integral lattice and a fan morphism to its map of integral
vectors. -/
@[expose, simps obj]
def forgetLattice : FanCat.{u, v} ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of X.N
  map f := AddCommGrpCat.ofHom f.hom.latticeMap

/-- The lattice functor takes a fan morphism to its map of integral vectors. -/
@[simp]
theorem forgetLattice_map_hom (f : X ⟶ Y) : (forgetLattice.map f).hom = f.hom.latticeMap := (rfl)

/-- A fan morphism is determined by its map of integral vectors, so `forgetLattice` is faithful. -/
instance : forgetLattice.{u, v}.Faithful where
  map_injective h := hom_ext <| FanHom.ext <| congrArg AddCommGrpCat.Hom.hom h

end FanCat

end TauCeti.Toric
