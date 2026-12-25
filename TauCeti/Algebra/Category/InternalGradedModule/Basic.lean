/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Internally graded modules

`InternalGradedModule` bundles a module with an `InternalGrading`.
Its morphisms are linear maps that preserve each homogeneous piece.
Shifting the gradings by `c` is the endofunctor `InternalGradedModule.shiftFunctor R c`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

/-- A bundled module with an internal grading indexed by `ι`. -/
structure InternalGradedModule (R : Type u) [Ring R] (ι : Type w) [DecidableEq ι] where
  /-- The total module. -/
  toModuleCat : ModuleCat.{v} R
  /-- The internal grading on the total module. -/
  grading : InternalGrading R toModuleCat ι

namespace InternalGradedModule

variable {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι]

/-- A morphism of `InternalGradedModule`s is a linear map preserving each homogeneous piece. -/
@[ext]
structure Hom (X Y : InternalGradedModule.{u, v, w} R ι) where
  /-- The linear map on the total modules. -/
  hom : X.toModuleCat →ₗ[R] Y.toModuleCat
  /-- The degree-preservation condition. -/
  map_mem : ∀ i {x}, x ∈ X.grading.piece i → hom x ∈ Y.grading.piece i

instance : Category (InternalGradedModule.{u, v, w} R ι) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ hx ↦ hx⟩
  comp f g := ⟨g.hom.comp f.hom, fun i _ hx ↦ g.map_mem i (f.map_mem i hx)⟩

/-- The identity of an internally graded module acts by the identity linear map. -/
@[simp] theorem id_hom (X : InternalGradedModule.{u, v, w} R ι) :
    (𝟙 X : X ⟶ X).hom = LinearMap.id := (rfl)

/-- Composition of internally graded morphisms composes their underlying linear maps. -/
@[simp] theorem comp_hom {X Y Z : InternalGradedModule.{u, v, w} R ι}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Internally graded morphisms are determined by their underlying linear maps. -/
@[ext] theorem hom_ext {X Y : InternalGradedModule.{u, v, w} R ι}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

variable (R) in
/-- The endofunctor which shifts the internal gradings by `c`, so that the piece of degree `p` of
the result is the original piece of degree `p + c`. It keeps the underlying linear maps. -/
abbrev shiftFunctor [AddGroup ι] (c : ι) :
    InternalGradedModule.{u, v, w} R ι ⥤ InternalGradedModule.{u, v, w} R ι where
  obj X := ⟨X.toModuleCat, X.grading.shift c⟩
  map f := ⟨f.hom, fun p x hx ↦ by
    rw [InternalGrading.shift_piece] at hx ⊢
    exact f.map_mem _ hx⟩

/-- Shifting the grading keeps the underlying module. -/
@[simp] theorem shiftFunctor_obj_toModuleCat [AddGroup ι] (c : ι)
    (X : InternalGradedModule.{u, v, w} R ι) :
    ((shiftFunctor R c).obj X).toModuleCat = X.toModuleCat := (rfl)

/-- The grading of the shifted module is the shift by `c` of the original grading. -/
@[simp] theorem shiftFunctor_obj_grading [AddGroup ι] (c : ι)
    (X : InternalGradedModule.{u, v, w} R ι) :
    ((shiftFunctor R c).obj X).grading = X.grading.shift c := (rfl)

/-- Shifting the gradings keeps the underlying linear map of a morphism. -/
@[simp] theorem shiftFunctor_map_hom [AddGroup ι] (c : ι) {X Y : InternalGradedModule.{u, v, w} R ι}
    (f : X ⟶ Y) : ((shiftFunctor R c).map f).hom = f.hom := (rfl)

end InternalGradedModule

end TauCeti
