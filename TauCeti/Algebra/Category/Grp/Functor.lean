/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.NatIso

/-!
# Natural isomorphisms of group-valued functors

Objectwise multiplicative equivalences to a common family give a natural isomorphism
when the two functors have the same action on corresponding elements.
-/

public section

open CategoryTheory

universe v

namespace GrpCat

/-- Identify two group functors objectwise with the same points. If each arrow
preserves the matching of points, the identifications give a natural isomorphism. -/
def isoOfPoints {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) :
    F ≅ G :=
  NatIso.ofComponents (fun X ↦ ((e X).trans (d X).symm).toGrpIso)
    fun {X Y} f ↦ by
      apply GrpCat.ext
      intro x
      rw [GrpCat.comp_apply, GrpCat.comp_apply]
      apply (d Y).injective
      -- The hom of toGrpIso applies its multiplicative equivalence on elements,
      -- here the composite of the first point map with the inverse second one.
      refine ((d Y).apply_symm_apply (e Y (F.map f x))).trans ?_
      exact h f x _ ((d X).apply_symm_apply _).symm

/-- The component of the natural isomorphism preserves the common point coordinates. -/
theorem isoOfPoints_hom_app {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) (X : C) (x : F.obj X) :
    d X ((isoOfPoints P e d h).hom.app X x) = e X x := by
  -- The component is the multiplicative equivalence `(e X).trans (d X).symm`.
  exact (d X).apply_symm_apply (e X x)

/-- The inverse component also preserves the common point coordinates. -/
theorem isoOfPoints_inv_app {C : Type*} [Category* C] {F G : C ⥤ GrpCat.{v}}
    (P : C → Type*) [∀ X, Mul (P X)]
    (e : ∀ X, F.obj X ≃* P X) (d : ∀ X, G.obj X ≃* P X)
    (h : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (y : G.obj X),
      e X x = d X y → e Y (F.map f x) = d Y (G.map f y)) (X : C) (y : G.obj X) :
    e X ((isoOfPoints P e d h).inv.app X y) = d X y := by
  -- The inverse component is the multiplicative equivalence `(d X).trans (e X).symm`.
  exact (e X).apply_symm_apply (d X y)

end GrpCat
