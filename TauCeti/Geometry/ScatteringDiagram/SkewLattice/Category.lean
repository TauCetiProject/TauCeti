/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Basic

/-!
# The category of skew lattice data

`TauCeti.SkewLatticeDatumCat` bundles a finite free integral lattice together with a
`TauCeti.SkewLatticeDatum` so that skew lattice data and their morphisms form a category,
equipped with a faithful forgetful functor to `AddCommGrpCat`.

## Main definitions

* `TauCeti.SkewLatticeDatumCat`: bundled skew lattice data, with object constructor
  `SkewLatticeDatumCat.of`.
* `TauCeti.SkewLatticeDatumCat.Hom.hom` and `TauCeti.SkewLatticeDatumCat.ofHom`: conversions
  between categorical morphisms and `SkewLatticeDatum.Hom`.
* `TauCeti.SkewLatticeDatumCat.isoOfEquiv` and `TauCeti.SkewLatticeDatumCat.equivOfIso`:
  correspondence between categorical isomorphisms and `SkewLatticeDatum.Equiv`.
* `TauCeti.SkewLatticeDatumCat.forgetLattice`: the faithful forgetful functor to `AddCommGrpCat`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- A skew lattice datum bundled with its underlying finite free lattice. -/
structure SkewLatticeDatumCat where
  /-- The underlying lattice. -/
  carrier : Type u
  /-- The additive group structure on the lattice. -/
  [addCommGroup : AddCommGroup carrier]
  /-- Finiteness of the lattice over `ℤ`. -/
  [moduleFinite : Module.Finite ℤ carrier]
  /-- Freeness of the lattice over `ℤ`. -/
  [moduleFree : Module.Free ℤ carrier]
  /-- The skew lattice datum on `carrier`. -/
  datum : SkewLatticeDatum carrier

attribute [instance] SkewLatticeDatumCat.addCommGroup SkewLatticeDatumCat.moduleFinite
  SkewLatticeDatumCat.moduleFree

namespace SkewLatticeDatumCat

variable {N : Type u} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]

/-- Bundle a skew lattice datum as an object of `SkewLatticeDatumCat`. -/
abbrev of (d : SkewLatticeDatum N) : SkewLatticeDatumCat.{u} := ⟨N, d⟩

/-- A morphism of bundled skew lattice data. -/
@[ext]
structure Hom (X Y : SkewLatticeDatumCat.{u}) where
  /-- The underlying `SkewLatticeDatum.Hom`. Use `Hom.hom` to access it. -/
  hom' : X.datum.Hom Y.datum

instance : Category SkewLatticeDatumCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨SkewLatticeDatum.Hom.id X.datum⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

variable {X Y Z : SkewLatticeDatumCat.{u}}

/-- The `SkewLatticeDatum.Hom` underlying a categorical morphism. -/
def Hom.hom (f : X ⟶ Y) : X.datum.Hom Y.datum := Hom.hom' f

/-- Regard a `SkewLatticeDatum.Hom` as a categorical morphism. -/
def ofHom (f : X.datum.Hom Y.datum) : X ⟶ Y := ⟨f⟩

/-- The underlying morphism of the identity is the identity. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = SkewLatticeDatum.Hom.id X.datum := (rfl)

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Converting a morphism to categorical form preserves its underlying morphism. -/
@[simp]
theorem hom_ofHom (f : X.datum.Hom Y.datum) : (ofHom f).hom = f := (rfl)

/-- Converting the underlying morphism of a categorical morphism recovers it. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := by
  cases f
  rfl

/-- Two categorical morphisms are equal if they agree on all vectors. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x : X.carrier, f.hom x = g.hom x) : f = g := by
  rw [← ofHom_hom f, ← ofHom_hom g]
  exact congrArg ofHom (SkewLatticeDatum.Hom.ext h)

/-- An isomorphism of skew lattice data induces a categorical isomorphism. -/
def isoOfEquiv (e : X.datum.Equiv Y.datum) : X ≅ Y where
  hom := ofHom e.toHom
  inv := ofHom e.symm.toHom
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext y; simp

/-- The forward map of the categorical isomorphism induced by an equivalence. -/
@[simp]
theorem isoOfEquiv_hom_hom_apply (e : X.datum.Equiv Y.datum) (x : X.carrier) :
    (isoOfEquiv e).hom.hom x = e x := e.toHom_apply x

/-- The inverse map of the categorical isomorphism induced by an equivalence. -/
@[simp]
theorem isoOfEquiv_inv_hom_apply (e : X.datum.Equiv Y.datum) (y : Y.carrier) :
    (isoOfEquiv e).inv.hom y = e.symm y := e.symm.toHom_apply y

/-- The inverse of a categorical isomorphism undoes its forward map pointwise. -/
@[simp]
theorem hom_inv_id_apply (e : X ≅ Y) (x : X.carrier) :
    e.inv.hom (e.hom.hom x) = x := by
  simpa only [hom_comp, SkewLatticeDatum.Hom.comp_apply, hom_id,
    SkewLatticeDatum.Hom.id_apply] using congrArg (fun f : X ⟶ X ↦ f.hom x) e.hom_inv_id

/-- The forward map of a categorical isomorphism undoes its inverse pointwise. -/
@[simp]
theorem inv_hom_id_apply (e : X ≅ Y) (y : Y.carrier) :
    e.hom.hom (e.inv.hom y) = y := hom_inv_id_apply e.symm y

/-- A categorical isomorphism induces a `SkewLatticeDatum.Equiv`. -/
def equivOfIso (e : X ≅ Y) : X.datum.Equiv Y.datum where
  toLinearEquiv :=
    { e.hom.hom.toLinearMap with
      invFun := e.inv.hom
      left_inv := hom_inv_id_apply e
      right_inv := inv_hom_id_apply e }
  map_unfrozen_iff x :=
    ⟨fun hx ↦ by simpa using e.inv.hom.map_unfrozen hx, e.hom.hom.map_unfrozen⟩
  map_dualSublattice_iff x :=
    ⟨fun hx ↦ by simpa using e.inv.hom.map_dualSublattice hx, e.hom.hom.map_dualSublattice⟩
  map_form x y := e.hom.hom.map_form x y

/-- The equivalence induced by a categorical isomorphism acts by its forward map. -/
@[simp]
theorem equivOfIso_apply (e : X ≅ Y) (x : X.carrier) :
    equivOfIso e x = e.hom.hom x := (rfl)

/-- Recover an equivalence after converting it to a categorical isomorphism. -/
@[simp]
theorem equivOfIso_isoOfEquiv (e : X.datum.Equiv Y.datum) : equivOfIso (isoOfEquiv e) = e :=
  SkewLatticeDatum.Equiv.ext fun x ↦ by simp

/-- Recover a categorical isomorphism after converting it to an equivalence. -/
@[simp]
theorem isoOfEquiv_equivOfIso (e : X ≅ Y) : isoOfEquiv (equivOfIso e) = e :=
  Iso.ext (hom_ext fun x ↦ by simp)

/-- The forgetful functor sending a skew lattice datum to its underlying abelian group. -/
def forgetLattice : SkewLatticeDatumCat.{u} ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of X.carrier
  map f := AddCommGrpCat.ofHom f.hom.toLinearMap.toAddMonoidHom

/-- The forgetful functor to `AddCommGrpCat` is faithful. -/
instance : forgetLattice.Faithful where
  map_injective {X Y f g} h := by
    ext x
    exact congrArg (fun φ : AddCommGrpCat.of X.carrier ⟶ AddCommGrpCat.of Y.carrier ↦ φ x) h

end SkewLatticeDatumCat

end TauCeti
