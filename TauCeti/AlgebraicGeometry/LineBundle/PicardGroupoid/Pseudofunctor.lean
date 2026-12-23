/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Core

/-!
# The pseudofunctor of Picard groupoids

Taking the core of the invertible-module pseudofunctor restricts its fibres to line bundles
and their isomorphisms. The fibre equivalence identifies this pullback with Picard pullback.
-/

public section

open CategoryTheory Opposite Bicategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- The contravariant pseudofunctor of line bundles and their isomorphisms. -/
-- The public component equations project objects and morphisms of the fibrewise core.
@[expose]
noncomputable def picardGroupoidPseudofunctor : SchPseudofunctor.{u} :=
  Descent.invertiblePseudofunctor.core

/-- The Picard pseudofunctor is the core of the invertible-module pseudofunctor. -/
theorem picardGroupoidPseudofunctor_def :
    picardGroupoidPseudofunctor.{u} = Descent.invertiblePseudofunctor.core := (rfl)

/-- Each Picard fibre is the core of the category of invertible modules. -/
@[simp]
theorem picardGroupoidPseudofunctor_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    picardGroupoidPseudofunctor.obj T = Cat.of (Core (Descent.invertiblePseudofunctor.obj T)) :=
  (rfl)

/-- The Picard map restricts invertible-module pullback to isomorphisms. -/
theorem picardGroupoidPseudofunctor_map {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') :
    picardGroupoidPseudofunctor.map f =
      (Descent.invertiblePseudofunctor.map f).toFunctor.core.toCatHom := (rfl)

/-- The underlying object of a Picard pullback is the invertible-module pullback. -/
@[simp]
theorem picardGroupoidPseudofunctor_map_obj_of
    {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (M : picardGroupoidPseudofunctor.obj T) :
    ((picardGroupoidPseudofunctor.map f).toFunctor.obj M).of =
      (Descent.invertiblePseudofunctor.map f).toFunctor.obj M.of :=
  Descent.invertiblePseudofunctor.core_map_obj_of f M

/-- A pulled back Picard morphism has the underlying pulled back module morphism. -/
@[simp↓]
theorem picardGroupoidPseudofunctor_map_iso_hom
    {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T')
    {M N : picardGroupoidPseudofunctor.obj T} (φ : M ⟶ N) :
    ((picardGroupoidPseudofunctor.map f).toFunctor.map φ).iso.hom =
      (Descent.invertiblePseudofunctor.map f).toFunctor.map φ.iso.hom := (rfl)

/-- The Picard unit retains the unit of invertible-module pullback. -/
@[simp]
theorem picardGroupoidPseudofunctor_mapId_hom_app_iso_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : picardGroupoidPseudofunctor.obj T) :
    ((picardGroupoidPseudofunctor.mapId T).hom.toNatTrans.app M).iso.hom =
      (Descent.invertiblePseudofunctor.mapId T).hom.toNatTrans.app M.of :=
  Descent.invertiblePseudofunctor.core_mapId_hom_app_iso_hom T M

/-- The inverse Picard unit retains the inverse unit of invertible-module pullback. -/
@[simp]
theorem picardGroupoidPseudofunctor_mapId_inv_app_iso_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : picardGroupoidPseudofunctor.obj T) :
    ((picardGroupoidPseudofunctor.mapId T).inv.toNatTrans.app M).iso.hom =
      (Descent.invertiblePseudofunctor.mapId T).inv.toNatTrans.app M.of :=
  Descent.invertiblePseudofunctor.core_mapId_inv_app_iso_hom T M

/-- The Picard composition comparison retains that of invertible-module pullback. -/
@[simp]
theorem picardGroupoidPseudofunctor_mapComp_hom_app_iso_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : picardGroupoidPseudofunctor.obj T) :
    ((picardGroupoidPseudofunctor.mapComp f g).hom.toNatTrans.app M).iso.hom =
      (Descent.invertiblePseudofunctor.mapComp f g).hom.toNatTrans.app M.of :=
  Descent.invertiblePseudofunctor.core_mapComp_hom_app_iso_hom f g M

/-- The inverse Picard composition comparison retains the inverse comparison underneath. -/
@[simp]
theorem picardGroupoidPseudofunctor_mapComp_inv_app_iso_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : picardGroupoidPseudofunctor.obj T) :
    ((picardGroupoidPseudofunctor.mapComp f g).inv.toNatTrans.app M).iso.hom =
      (Descent.invertiblePseudofunctor.mapComp f g).inv.toNatTrans.app M.of :=
  Descent.invertiblePseudofunctor.core_mapComp_inv_app_iso_hom f g M

/-- The fibre of the Picard pseudofunctor is a groupoid. -/
instance picardGroupoidPseudofunctor_isGroupoid (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsGroupoid (picardGroupoidPseudofunctor.obj T) :=
  Descent.invertiblePseudofunctor.core_obj_isGroupoid T

/-- Over each scheme the fibre of the pseudofunctor is its Picard groupoid.
The equivalence is the core of `Descent.invertiblePseudofunctorEquiv`. -/
-- The morphism and pullback comparison equations use the functor's object map in their types.
@[expose]
noncomputable def picardGroupoidPseudofunctorEquiv (X : Scheme.{u}) :
    picardGroupoidPseudofunctor.obj (.mk (op X)) ≌ picardGroupoid X :=
  (Descent.invertiblePseudofunctorEquiv X).core

/-- The Picard comparison restricts the fibre equivalence to isomorphisms. -/
theorem picardGroupoidPseudofunctorEquiv_functor (X : Scheme.{u}) :
    (picardGroupoidPseudofunctorEquiv X).functor =
      (Descent.invertiblePseudofunctorEquiv X).functor.core := (rfl)

/-- The inverse Picard comparison restricts the inverse fibre equivalence. -/
theorem picardGroupoidPseudofunctorEquiv_inverse (X : Scheme.{u}) :
    (picardGroupoidPseudofunctorEquiv X).inverse =
      (Descent.invertiblePseudofunctorEquiv X).inverse.core := (rfl)

/-- On underlying objects the Picard comparison is the invertible-module comparison. -/
@[simp]
theorem picardGroupoidPseudofunctorEquiv_functor_obj_of (X : Scheme.{u})
    (M : picardGroupoidPseudofunctor.obj (.mk (op X))) :
    ((picardGroupoidPseudofunctorEquiv X).functor.obj M).of =
      (Descent.invertiblePseudofunctorEquiv X).functor.obj M.of := (rfl)

/-- The fibre comparison applies the invertible-module equivalence to the underlying map. -/
@[simp↓]
theorem picardGroupoidPseudofunctorEquiv_functor_map_iso_hom (X : Scheme.{u})
    {M N : picardGroupoidPseudofunctor.obj (.mk (op X))} (φ : M ⟶ N) :
    ((picardGroupoidPseudofunctorEquiv X).functor.map φ).iso.hom =
      (Descent.invertiblePseudofunctorEquiv X).functor.map φ.iso.hom := (rfl)

/-- The inverse Picard comparison applies the inverse invertible-module comparison to objects. -/
@[simp]
theorem picardGroupoidPseudofunctorEquiv_inverse_obj_of (X : Scheme.{u})
    (L : picardGroupoid X) :
    ((picardGroupoidPseudofunctorEquiv X).inverse.obj L).of =
      (Descent.invertiblePseudofunctorEquiv X).inverse.obj L.of := (rfl)

/-- The inverse Picard comparison applies the inverse invertible-module comparison to maps. -/
@[simp↓]
theorem picardGroupoidPseudofunctorEquiv_inverse_map_iso_hom (X : Scheme.{u})
    {L K : picardGroupoid X} (φ : L ⟶ K) :
    ((picardGroupoidPseudofunctorEquiv X).inverse.map φ).iso.hom =
      (Descent.invertiblePseudofunctorEquiv X).inverse.map φ.iso.hom := (rfl)

/-- Restricting the Picard pseudofunctor along `f` agrees with Picard groupoid pullback
under the fibre equivalences. -/
noncomputable def picardGroupoidPseudofunctorEquivPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (picardGroupoidPseudofunctor.map f.op.toLoc).toFunctor ⋙
        (picardGroupoidPseudofunctorEquiv X).functor ≅
      (picardGroupoidPseudofunctorEquiv Y).functor ⋙ picardGroupoid.pullback f :=
  Iso.core (Descent.invertiblePseudofunctorEquivPullbackIso f)

/-- Each component of Picard pullback comes from the corresponding invertible-sheaf isomorphism. -/
@[simp]
theorem picardGroupoidPseudofunctorEquivPullbackIso_hom_app_iso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : picardGroupoidPseudofunctor.obj (.mk (op Y))) :
    ((picardGroupoidPseudofunctorEquivPullbackIso f).hom.app M).iso =
      (Descent.invertiblePseudofunctorEquivPullbackIso f).app M.of := (rfl)

/-- The inverse comparison uses the inverse of the corresponding invertible-sheaf isomorphism. -/
@[simp]
theorem picardGroupoidPseudofunctorEquivPullbackIso_inv_app_iso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : picardGroupoidPseudofunctor.obj (.mk (op Y))) :
    ((picardGroupoidPseudofunctorEquivPullbackIso f).inv.app M).iso =
      ((Descent.invertiblePseudofunctorEquivPullbackIso f).app M.of).symm := (rfl)

/-- The Picard fibre equivalence preserves the pullback identity comparison. -/
theorem picardGroupoidPseudofunctorEquivPullbackIso_id (X : Scheme.{u})
    (M : picardGroupoidPseudofunctor.obj (.mk (op X))) :
    (picardGroupoidPseudofunctorEquiv X).functor.map
        ((picardGroupoidPseudofunctor.mapId (.mk (op X))).hom.toNatTrans.app M) =
      (picardGroupoidPseudofunctorEquivPullbackIso (𝟙 X)).hom.app M ≫
      (picardGroupoid.pullbackId X).hom.app
        ((picardGroupoidPseudofunctorEquiv X).functor.obj M) := by
  apply Core.hom_ext
  simp only [coreCategory_comp_iso,
    picardGroupoidPseudofunctorEquiv_functor_map_iso_hom,
    picardGroupoidPseudofunctor_mapId_hom_app_iso_hom,
    picardGroupoidPseudofunctorEquivPullbackIso_hom_app_iso,
    picardGroupoid.pullbackId_hom_app_iso]
  -- Taking the hom of a component isomorphism gives the underlying natural transformation.
  exact Descent.invertiblePseudofunctorEquivPullbackIso_id X M.of

/-- The Picard fibre equivalence preserves the pullback composition comparison. -/
theorem picardGroupoidPseudofunctorEquivPullbackIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (M : picardGroupoidPseudofunctor.obj (.mk (op Z))) :
    (picardGroupoidPseudofunctorEquiv X).functor.map
        ((picardGroupoidPseudofunctor.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app M) ≫
      (picardGroupoidPseudofunctorEquivPullbackIso f).hom.app
        ((picardGroupoidPseudofunctor.map g.op.toLoc).toFunctor.obj M) ≫
      (picardGroupoid.pullback f).map ((picardGroupoidPseudofunctorEquivPullbackIso g).hom.app M) =
    (picardGroupoidPseudofunctorEquivPullbackIso (f ≫ g)).hom.app M ≫
    (picardGroupoid.pullbackComp f g).inv.app
      ((picardGroupoidPseudofunctorEquiv Z).functor.obj M) := by
  apply Core.hom_ext
  simp only [coreCategory_comp_iso, Iso.trans_hom,
    picardGroupoidPseudofunctorEquiv_functor_map_iso_hom,
    picardGroupoidPseudofunctor_mapComp_hom_app_iso_hom,
    picardGroupoidPseudofunctorEquivPullbackIso_hom_app_iso,
    picardGroupoid.pullbackComp_inv_app_iso]
  -- The core of invertible-sheaf pullback maps the underlying morphism by pullback.
  exact Descent.invertiblePseudofunctorEquivPullbackIso_comp f g M.of

end TauCeti.AlgebraicGeometry
