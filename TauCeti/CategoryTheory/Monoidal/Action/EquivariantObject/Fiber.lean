/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Pseudofunctor.Fiber

/-!
# Equivariant objects in a fibre of a pseudofunctor

Let `F : LocallyDiscrete D ⥤ᵖ Cat` be a pseudofunctor and `ρ : H →* End d` an action of a monoid `H`
on an object `d` of `D`. The equivariant objects for the action of `H` on the category `F(d)`
(`CategoryTheory.Pseudofunctor.ActionFiber`) are the objects `M` of `F(d)` with isomorphisms
`F(ρ h) M ≅ M` whose value at a product `h h'` is the composite

`F(ρ (h h')) M ≅ F(ρ h) (F(ρ h') M) ≅ F(ρ h) M ≅ M`.

This file gives the constructors and projections in these terms, as statements in the category
`F(d)` which do not mention the action of `Discrete H`. By definition `F.ActionFiber ρ` is `F(d)`,
and `fiberObj`, `fiberIso` and `fiberHom` are the fields of an equivariant object and of a morphism.
The proofs in this file use this, since `rw` does not see through the type synonym. In other files
`TauCeti.EquivariantObject.fiberHom_def` relates `fiberHom` to the general API.

## Main definitions

* `TauCeti.EquivariantObject.fiberObj`, `TauCeti.EquivariantObject.fiberIso`: the object of `F(d)`
  and its isomorphisms, with `TauCeti.EquivariantObject.fiberIso_mul_hom` and
  `TauCeti.EquivariantObject.fiberIso_one`.
* `TauCeti.EquivariantObject.ofFiber`: the constructor from an object of `F(d)`.
* `TauCeti.EquivariantObject.fiberHom`, `TauCeti.EquivariantObject.homOfFiber`: morphisms.

## References

* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §3.8.
-/

public section

universe u v' u'

namespace TauCeti.EquivariantObject

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction

variable {D : Type*} [Category* D] {F : LocallyDiscrete D ⥤ᵖ Cat.{v', u'}} {d : D}
  {H : Type u} [Monoid H] {ρ : H →* End d}

/-- The object of `F(d)` underlying an equivariant object. -/
@[expose]
def fiberObj (A : EquivariantObject H (F.ActionFiber ρ)) : F.obj (.mk d) :=
  A.obj

/-- The isomorphism `F(ρ h) M ≅ M` of an equivariant object. -/
@[expose]
def fiberIso (A : EquivariantObject H (F.ActionFiber ρ)) (h : H) :
    (F.map (ρ h).asHom.toLoc).toFunctor.obj A.fiberObj ≅ A.fiberObj :=
  A.iso ⟨h⟩

/-- **The coherence condition** of an equivariant object of `F(d)`, in terms of the composition
comparison of `F`. -/
lemma fiberIso_mul_hom (A : EquivariantObject H (F.ActionFiber ρ)) (h h' : H) :
    (A.fiberIso (h * h')).hom =
      (F.mapComp' (ρ h').asHom.toLoc (ρ h).asHom.toLoc (ρ (h * h')).asHom.toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).hom.toNatTrans.app A.fiberObj ≫
          (F.map (ρ h).asHom.toLoc).toFunctor.map (A.fiberIso h').hom ≫ (A.fiberIso h).hom :=
  (A.iso_tensor ⟨h⟩ ⟨h'⟩).trans <| congrArg (· ≫ _)
    (congrArg Iso.hom (F.actionFiber_actionAssocIso ⟨h⟩ ⟨h'⟩ A.obj))

/-- The isomorphism of an equivariant object of `F(d)` at the unit is the unit comparison of `F`. -/
@[simp]
lemma fiberIso_one (A : EquivariantObject H (F.ActionFiber ρ)) :
    A.fiberIso 1 =
      (Cat.Hom.toNatIso (F.mapId' (ρ 1).asHom.toLoc (by simp))).app A.fiberObj :=
  A.iso_unit.trans (F.actionFiber_actionUnitIso A.obj)

/-- An object `M` of `F(d)` with isomorphisms `F(ρ h) M ≅ M` that are compatible with products is an
equivariant object. -/
@[expose]
def ofFiber (M : F.obj (.mk d)) (φ : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.obj M ≅ M)
    (hφ : ∀ h h', (φ (h * h')).hom =
      (F.mapComp' (ρ h').asHom.toLoc (ρ h).asHom.toLoc (ρ (h * h')).asHom.toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).hom.toNatTrans.app M ≫
          (F.map (ρ h).asHom.toLoc).toFunctor.map (φ h').hom ≫ (φ h).hom) :
    EquivariantObject H (F.ActionFiber ρ) where
  obj := M
  iso c := φ c.as
  iso_tensor c c' := (hφ c.as c'.as).trans <| congrArg (· ≫ _)
    (congrArg Iso.hom (F.actionFiber_actionAssocIso (ρ := ρ) c c' M)).symm

section OfFiber

variable (M : F.obj (.mk d)) (φ : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.obj M ≅ M)
  (hφ : ∀ h h', (φ (h * h')).hom =
    (F.mapComp' (ρ h').asHom.toLoc (ρ h).asHom.toLoc (ρ (h * h')).asHom.toLoc
      (by simp [← Quiver.Hom.comp_toLoc])).hom.toNatTrans.app M ≫
        (F.map (ρ h).asHom.toLoc).toFunctor.map (φ h').hom ≫ (φ h).hom)

@[simp]
lemma fiberObj_ofFiber : (ofFiber M φ hφ).fiberObj = M :=
  rfl

@[simp]
lemma fiberIso_ofFiber (h : H) : (ofFiber M φ hφ).fiberIso h = φ h :=
  rfl

end OfFiber

variable {A B : EquivariantObject H (F.ActionFiber ρ)}

/-- The morphism of `F(d)` underlying a morphism of equivariant objects. -/
def fiberHom (f : A ⟶ B) : A.fiberObj ⟶ B.fiberObj :=
  f.hom

/-- The morphism `fiberHom f` of `F(d)` is the underlying morphism `f.hom` in `F.ActionFiber ρ`. -/
lemma fiberHom_def (f : A ⟶ B) : fiberHom f = f.hom :=
  (rfl)

/-- Morphisms of equivariant objects are equal if the underlying morphisms of `F(d)` are. -/
@[ext high]
lemma fiberHom_ext {f g : A ⟶ B} (h : fiberHom f = fiberHom g) : f = g :=
  hom_ext h

/-- The morphism underlying a morphism of equivariant objects commutes with the isomorphisms. -/
@[reassoc (attr := simp)]
lemma map_fiberHom_comp_fiberIso_hom (f : A ⟶ B) (h : H) :
    (F.map (ρ h).asHom.toLoc).toFunctor.map (fiberHom f) ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ fiberHom f :=
  f.comm ⟨h⟩

/-- A morphism of `F(d)` which commutes with the isomorphisms of two equivariant objects is a
morphism of equivariant objects. -/
def homOfFiber (f : A.fiberObj ⟶ B.fiberObj)
    (hf : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map f ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ f) : A ⟶ B where
  hom := f
  comm c := hf c.as

@[simp]
lemma fiberHom_homOfFiber (f : A.fiberObj ⟶ B.fiberObj)
    (hf : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map f ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ f) : fiberHom (homOfFiber f hf) = f :=
  (rfl)

/-- A morphism of equivariant objects is the one given by its underlying morphism of `F(d)`. -/
@[simp]
lemma homOfFiber_fiberHom (f : A ⟶ B) :
    homOfFiber (fiberHom f) (map_fiberHom_comp_fiberIso_hom f) = f :=
  fiberHom_ext (fiberHom_homOfFiber _ _)

@[simp]
lemma fiberHom_id (A : EquivariantObject H (F.ActionFiber ρ)) : fiberHom (𝟙 A) = 𝟙 A.fiberObj :=
  (rfl)

@[reassoc, simp]
lemma fiberHom_comp {E : EquivariantObject H (F.ActionFiber ρ)} (f : A ⟶ B) (g : B ⟶ E) :
    fiberHom (f ≫ g) = fiberHom f ≫ fiberHom g :=
  (rfl)

/-- The morphism of equivariant objects given by the identity of `F(d)` is the identity. -/
@[simp]
lemma homOfFiber_id (A : EquivariantObject H (F.ActionFiber ρ))
    (h : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map (𝟙 A.fiberObj) ≫ (A.fiberIso h).hom =
      (A.fiberIso h).hom ≫ 𝟙 A.fiberObj) : homOfFiber (𝟙 A.fiberObj) h = 𝟙 A :=
  fiberHom_ext (fiberHom_homOfFiber _ _)

/-- The composite of two morphisms of equivariant objects given by morphisms of `F(d)` is given by
the composite in `F(d)`. -/
@[reassoc (attr := simp)]
lemma homOfFiber_comp {E : EquivariantObject H (F.ActionFiber ρ)} (f : A.fiberObj ⟶ B.fiberObj)
    (g : B.fiberObj ⟶ E.fiberObj)
    (hf : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map f ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ f)
    (hg : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map g ≫ (E.fiberIso h).hom =
      (B.fiberIso h).hom ≫ g) :
    homOfFiber f hf ≫ homOfFiber g hg = homOfFiber (f ≫ g) fun h ↦ by
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hg, reassoc_of% hf h] :=
  fiberHom_ext (fiberHom_homOfFiber _ _).symm

/-- An isomorphism of `F(d)` which commutes with the isomorphisms of two equivariant objects is an
isomorphism of equivariant objects. -/
def isoOfFiber (e : A.fiberObj ≅ B.fiberObj)
    (he : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map e.hom ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ e.hom) : A ≅ B :=
  isoMk (X := A) (Y := B) e fun c ↦ he c.as

@[simp]
lemma fiberHom_isoOfFiber_hom (e : A.fiberObj ≅ B.fiberObj)
    (he : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map e.hom ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ e.hom) : fiberHom (isoOfFiber e he).hom = e.hom :=
  (rfl)

@[simp]
lemma fiberHom_isoOfFiber_inv (e : A.fiberObj ≅ B.fiberObj)
    (he : ∀ h, (F.map (ρ h).asHom.toLoc).toFunctor.map e.hom ≫ (B.fiberIso h).hom =
      (A.fiberIso h).hom ≫ e.hom) : fiberHom (isoOfFiber e he).inv = e.inv :=
  (rfl)

end TauCeti.EquivariantObject
