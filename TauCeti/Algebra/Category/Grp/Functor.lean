/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.NatIso

/-!
# Natural transformations of group-valued functors

If the values of a group-valued functor `G` are identified with a family of groups, objectwise
homomorphisms from another functor to this family give a natural transformation to `G` when the two
functors have the same action on corresponding elements. Objectwise multiplicative equivalences
give a natural isomorphism. The values of a natural transformation do not change when the groups are
regarded as monoids.
-/

public section

open CategoryTheory

universe v

namespace TauCeti.GrpCat

/-- Forgetting inverses, a natural transformation of group-valued functors has the same values. -/
theorem whiskerRight_forget₂_app_apply {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (α : F ⟶ G) (X : C) (x : F.obj X) :
    (Functor.whiskerRight α (forget₂ GrpCat MonCat)).app X x = α.app X x := by
  rw [Functor.whiskerRight_app]
  -- Here `x` is also a point of the underlying monoid of `F.obj X`, which has the same points by
  -- definition.
  exact GrpCat.forget₂_map (α.app X) x

/-- A family of homomorphisms from the groups `F X` to groups `P X` that are identified with the
groups `G X` gives a natural transformation `F ⟶ G`, if each arrow preserves the matching of
points. -/
def homOfPoints {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X →ₙ* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) :
    F ⟶ G where
  app X := GrpCat.ofHom (MonoidHom.mk' (fun x ↦ (d X).symm (e X x)) fun x y ↦ by
    rw [map_mul, map_mul])
  naturality {X Y} f := by
    apply GrpCat.ext
    intro x
    rw [GrpCat.comp_apply, GrpCat.comp_apply]
    apply (d Y).injective
    -- The components apply `(d _).symm` to the value of `e _`.
    refine ((d Y).apply_symm_apply (e Y (F.map f x))).trans ?_
    exact h f x _ ((d X).apply_symm_apply _).symm

/-- The components of `homOfPoints` are the given homomorphisms, in the coordinates `P X`. -/
theorem homOfPoints_app {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X →ₙ* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) (X : C) (x : F.obj X) :
    d X ((homOfPoints P e d h).app X x) = e X x := by
  -- The component applies `(d X).symm` to `e X x`.
  exact (d X).apply_symm_apply (e X x)

/-- Identify two group functors objectwise with the same points. If each arrow
preserves the matching of points, the identifications give a natural isomorphism. -/
def isoOfPoints {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) :
    F ≅ G where
  hom := homOfPoints P (fun X ↦ (e X).toMulHom) d h
  inv := homOfPoints P (fun X ↦ (d X).toMulHom) e fun f x y hxy ↦ (h f y x hxy.symm).symm
  hom_inv_id := by
    ext X x
    rw [NatTrans.comp_app, GrpCat.comp_apply, NatTrans.id_app, GrpCat.id_apply]
    exact (e X).injective ((homOfPoints_app P (fun X ↦ (d X).toMulHom) e _ X _).trans
      (homOfPoints_app P (fun X ↦ (e X).toMulHom) d h X x))
  inv_hom_id := by
    ext X x
    rw [NatTrans.comp_app, GrpCat.comp_apply, NatTrans.id_app, GrpCat.id_apply]
    exact (d X).injective ((homOfPoints_app P (fun X ↦ (e X).toMulHom) d h X _).trans
      (homOfPoints_app P (fun X ↦ (d X).toMulHom) e _ X x))

/-- The component of the natural isomorphism preserves the common point coordinates. -/
theorem isoOfPoints_hom_app {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) (X : C) (x : F.obj X) :
    d X ((isoOfPoints P e d h).hom.app X x) = e X x :=
  homOfPoints_app P (fun X ↦ (e X).toMulHom) d h X x

/-- The forward direction of `isoOfPoints` is `homOfPoints`. -/
theorem isoOfPoints_hom {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) :
    (isoOfPoints P e d h).hom = homOfPoints P (fun X ↦ (e X).toMulHom) d h :=
  (rfl)

/-- The inverse component also preserves the common point coordinates. -/
theorem isoOfPoints_inv_app {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) (X : C) (y : G.obj X) :
    e X ((isoOfPoints P e d h).inv.app X y) = d X y :=
  homOfPoints_app P (fun X ↦ (d X).toMulHom) e (fun f x y hxy ↦ (h f y x hxy.symm).symm) X y

end TauCeti.GrpCat
