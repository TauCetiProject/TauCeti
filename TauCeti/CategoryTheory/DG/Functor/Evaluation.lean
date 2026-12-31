/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.Category

/-!
# Evaluation of DG functors

Evaluation at an object is an enriched functor. In particular it acts on homogeneous natural
families in every degree and descends to the homotopy category.
-/

public section

open CategoryTheory

namespace TauCeti.DGFunctor

universe v u

variable (R : Type v) [CommRing R] {C : Type v} {D : Type u}
  [DGCategory R C] [DGCategory R D]

/-- Evaluation of a DG functor and of its homogeneous transformations at an object. -/
-- The object map must reduce for the homogeneous component formula.
@[expose]
noncomputable def evaluation (X : C) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (DGFunctor R C D) D :=
  EnrichedFunctor.ofDGMap (fun F ↦ F.toEnrichedFunctor.obj X) (fun n ↦ dgApp R n X)
    (fun _ η ↦ dgApp_dgDifferential R η X) (fun F ↦ dgApp_dgId R F X)
    (fun η θ h ↦ dgApp_dgComp R η θ h X)

@[simp]
theorem evaluation_obj (X : C) (F : DGFunctor R C D) :
    (evaluation R X).obj F = F.toEnrichedFunctor.obj X :=
  (rfl)

@[simp]
theorem evaluation_dgMap (X : C) {F G : DGFunctor R C D} {n : ℤ} (η : DGHom R n F G) :
    (evaluation R X).dgMap n η = dgApp R n X η := by
  exact EnrichedFunctor.dgMap_ofDGMap (fun F ↦ F.toEnrichedFunctor.obj X) (fun n ↦ dgApp R n X)
    (fun _ η ↦ dgApp_dgDifferential R η X) (fun F ↦ dgApp_dgId R F X)
    (fun η θ h ↦ dgApp_dgComp R η θ h X) n η

end TauCeti.DGFunctor
