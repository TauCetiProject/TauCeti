/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Basic

/-!
# The preadditive category of modules over a functor

Morphisms of modules over a presheaf `F` on the algebraic affine site are added pointwise: the
sum of two families of linear maps commuting with base change again commutes with base change,
because extension of scalars is an additive functor (the instance in
`TauCeti.Algebra.Category.ModuleCat.ChangeOfRings`). This makes `Module F` a preadditive
category.

## Main declarations

* `TauCeti.FunctorOfPoints.Module.instPreadditive`: the preadditive structure, with
  `(f + g).app x = f.app x + g.app x` (`add_app`); evaluation at a point is additive
  (`additive_evalAt`).
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

variable {M N : Module F}

instance : Zero (M ⟶ N) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩

instance : Add (M ⟶ N) where
  add f g := ⟨fun x ↦ f.app x + g.app x, fun φ x ↦ by simp [Preadditive.add_comp]⟩

instance : Neg (M ⟶ N) where
  neg f := ⟨fun x ↦ -f.app x, fun φ x ↦ by simp⟩

instance : Sub (M ⟶ N) where
  sub f g := ⟨fun x ↦ f.app x - g.app x, fun φ x ↦ by simp [Preadditive.sub_comp]⟩

instance : SMul ℕ (M ⟶ N) where
  smul n f := ⟨fun x ↦ n • f.app x, fun φ x ↦ by simp⟩

instance : SMul ℤ (M ⟶ N) where
  smul n f := ⟨fun x ↦ n • f.app x, fun φ x ↦ by simp⟩

@[simp]
lemma zero_app {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : (0 : M ⟶ N).app x = 0 :=
  rfl

@[simp]
lemma add_app (f g : M ⟶ N) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (f + g).app x = f.app x + g.app x :=
  rfl

@[simp]
lemma neg_app (f : M ⟶ N) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (-f).app x = -f.app x :=
  rfl

@[simp]
lemma sub_app (f g : M ⟶ N) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (f - g).app x = f.app x - g.app x :=
  rfl

@[simp]
lemma nsmul_app (n : ℕ) (f : M ⟶ N) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (n • f).app x = n • f.app x :=
  rfl

@[simp]
lemma zsmul_app (n : ℤ) (f : M ⟶ N) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (n • f).app x = n • f.app x :=
  rfl

/-- Morphisms of modules over `F` form an abelian group under pointwise addition, transported
along the injection into families of morphisms at the points. -/
instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup
    (fun f ↦ (fun _ x ↦ f.app x : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))),
      M.obj x ⟶ N.obj x))
    (fun _ _ h ↦ hom_ext fun x ↦ congrFun (congrFun h _) x) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instPreadditive : Preadditive (Module F) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

instance additive_evalAt {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (evalAt (F := F) x).Additive where
  map_add := rfl

end Module

end TauCeti.FunctorOfPoints
