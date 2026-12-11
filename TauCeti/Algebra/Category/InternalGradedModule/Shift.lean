/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.InternalGradedModule.Basic
public import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Translation of internally graded modules

Translation by `c` keeps the total module and replaces its degree-`p` piece by the
original degree-`p + c` piece. Degree-preserving linear maps remain degree-preserving
under simultaneous translation of their source and target. This gives a functor on
internally graded modules, over any ring and for degrees in any additive group.

The integer shift structure and its comparison with Mathlib's shifts of graded objects
are constructed in `TauCeti.Algebra.Module.GradedModule.GradedObject.Shift`.
-/

public section

open CategoryTheory

namespace TauCeti.InternalGradedModule

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} [DecidableEq ι] [AddGroup ι]

/-- Regrade an internally graded module by translation, keeping its total module and all
underlying linear maps unchanged. -/
abbrev gradingShiftFunctor (R : Type u) [Ring R] {ι : Type w} [DecidableEq ι] [AddGroup ι]
    (c : ι) : InternalGradedModule.{u, v, w} R ι ⥤ InternalGradedModule.{u, v, w} R ι where
  obj X := ⟨X.toModuleCat, X.grading.shift c⟩
  map f := ⟨f.hom, fun p _ hx ↦ by
    simpa only [InternalGrading.shift_piece] using
      f.map_mem (p + c) (by simpa only [InternalGrading.shift_piece] using hx)⟩

/-- Translation does not change the total module. -/
@[simp] theorem gradingShiftFunctor_obj_toModuleCat (c : ι)
    (X : InternalGradedModule.{u, v, w} R ι) :
    ((gradingShiftFunctor R c).obj X).toModuleCat = X.toModuleCat := (rfl)

/-- Translation of an object shifts its internal grading. -/
@[simp] theorem gradingShiftFunctor_obj_grading (c : ι)
    (X : InternalGradedModule.{u, v, w} R ι) :
    ((gradingShiftFunctor R c).obj X).grading = X.grading.shift c := (rfl)

/-- Translation of a morphism keeps its underlying linear map. -/
@[simp] theorem gradingShiftFunctor_map_hom (c : ι)
    {X Y : InternalGradedModule.{u, v, w} R ι} (f : X ⟶ Y) :
    ((gradingShiftFunctor R c).map f).hom = f.hom := (rfl)

end TauCeti.InternalGradedModule
