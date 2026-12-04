/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Basic

/-!
# The preadditive category of modules over a functor

Morphisms of modules over a presheaf `F` on the algebraic affine site are added pointwise: the
sum of two families of linear maps commuting with base change again commutes with base change,
because extension of scalars is an additive functor. This makes `Module F` a preadditive
category.

## Main declarations

* `TauCeti.FunctorOfPoints.Module.instPreadditive`: the preadditive structure, with
  `(f + g).app x = f.app x + g.app x` (`add_app`).
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- Extension of scalars is additive, being a left adjoint. -/
instance additive_extendScalars {A B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    (ModuleCat.extendScalars.{u, u, u} (φ.hom : A →+* B)).Additive :=
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (ModuleCat.extendScalars.{u, u, u} (φ.hom : A →+* B))
  Functor.additive_of_preservesBinaryBiproducts _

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

/-- The morphisms of modules over `F` as families of morphisms at the points. -/
@[expose]
def homToPi (f : M ⟶ N) :
    ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), M.obj x ⟶ N.obj x :=
  fun _ x ↦ f.app x

lemma homToPi_injective : Function.Injective (homToPi (M := M) (N := N)) :=
  fun _ _ h ↦ hom_ext fun x ↦ congrFun (congrFun h _) x

instance : AddCommGroup (M ⟶ N) :=
  homToPi_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instPreadditive : Preadditive (Module F) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

end Module

end TauCeti.FunctorOfPoints
