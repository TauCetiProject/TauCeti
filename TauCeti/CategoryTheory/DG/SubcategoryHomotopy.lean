/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.DG.QuasiEquivalence

/-!
# Homotopy categories of full DG subcategories

Degree-zero cohomology identifies the homotopy category of a full DG subcategory with the
ordinary full subcategory of the ambient homotopy category on the same objects.
-/

public section

open CategoryTheory

namespace TauCeti.DGFullSubcategory

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]

noncomputable section

variable {P : C → Prop} {Q : ObjectProperty (DGHomotopyCategory R C)}
  (h : ∀ X, Q (DGHomotopyCategory.of R X) ↔ P X)

/-- Passing to degree-zero cohomology commutes with taking a full DG subcategory. The
resulting equivalence identifies its homotopy category with the ordinary full subcategory
on the same objects. -/
def homotopyCategoryEquivalence :
    DGHomotopyCategory R (DGFullSubcategory P) ≌ Q.FullSubcategory := by
  let I := (inclusion (R := R) (P := P)).mapDGHomotopyCategory
  let F := Q.lift I fun X ↦ by
    dsimp only [I, EnrichedFunctor.mapDGHomotopyCategory]
    rw [inclusion_obj]
    exact (h _).2 (DGHomotopyCategory.underlying R X).property
  have : I.Full := isQuasiFullyFaithful_inclusion.full_mapDGHomotopyCategory
  have : I.Faithful := isQuasiFullyFaithful_inclusion.faithful_mapDGHomotopyCategory
  have : F.EssSurj := ⟨fun X ↦ by
    have e := DGHomotopyCategory.of_underlying R X.obj
    let Y : DGFullSubcategory P :=
      ⟨DGHomotopyCategory.underlying R X.obj, (h _).1 (e.symm ▸ X.property)⟩
    refine ⟨DGHomotopyCategory.of R Y, ⟨Q.fullyFaithfulι.preimageIso (eqToIso ?_)⟩⟩
    rw [ObjectProperty.ι_obj_lift_obj]
    simp only [I, EnrichedFunctor.mapDGHomotopyCategory_obj_of, inclusion_obj, Y, e,
      ObjectProperty.ι_obj]⟩
  letI : F.IsEquivalence :=
    { full := by dsimp only [F]; infer_instance
      faithful := by dsimp only [F]; infer_instance }
  exact F.asEquivalence

/-- The comparison sends an object to the homotopy object on its ambient DG object. -/
@[simp]
theorem homotopyCategoryEquivalence_functor_obj_obj
    (X : DGHomotopyCategory R (DGFullSubcategory P)) :
    ((homotopyCategoryEquivalence h).functor.obj X).obj =
      DGHomotopyCategory.of R (DGHomotopyCategory.underlying R X).obj := by
  unfold homotopyCategoryEquivalence
  rw [Functor.asEquivalence_functor]
  exact congrArg (DGHomotopyCategory.of R)
    (inclusion_obj R (DGHomotopyCategory.underlying R X))

/-- The homotopy-category comparison commutes with inclusion into the ambient homotopy
category. -/
def homotopyCategoryEquivalenceCompInclusionIso :
    (homotopyCategoryEquivalence h).functor ⋙ Q.ι ≅
      (inclusion (R := R) (P := P)).mapDGHomotopyCategory := by
  unfold homotopyCategoryEquivalence
  exact Q.liftCompιIso _ _

end

end TauCeti.DGFullSubcategory
