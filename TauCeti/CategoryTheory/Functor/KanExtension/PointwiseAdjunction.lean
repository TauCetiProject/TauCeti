/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Pointwise left Kan extension along a left adjoint

The terminal object of each comma category is given by the counit, so precomposition
with the right adjoint realizes the pointwise Kan extension.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor.LeftExtension

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) (P : C ⥤ A)

/-- Precomposition with a right adjoint gives a left extension along the left adjoint. -/
def ofAdjunction : LeftExtension L P :=
  LeftExtension.mk (R ⋙ P)
    ((Functor.leftUnitor P).inv ≫ Functor.whiskerRight h.unit P ≫
      (Functor.associator L R P).hom)

/-- The underlying functor is precomposition with the right adjoint. -/
@[simp]
theorem ofAdjunction_right : (ofAdjunction h P).right = R ⋙ P := by
  unfold ofAdjunction
  rfl

/-- The universal map is induced by the unit at every source object. -/
theorem ofAdjunction_hom_app (X : C) :
    (ofAdjunction h P).hom.app X = P.map (h.unit.app X) ≫
      eqToHom (congrArg (fun F : D ⥤ A ↦ F.obj (L.obj X)) (ofAdjunction_right h P).symm) := by
  simp [ofAdjunction]

/-- The left extension given by a right adjoint is a pointwise left Kan extension. -/
def ofAdjunctionIsPointwiseAt (Y : D) :
    (ofAdjunction h P).IsPointwiseLeftKanExtensionAt Y := by
  refine (colimitOfDiagramTerminal (mkTerminalOfRightAdjoint R h Y)
    (CostructuredArrow.proj L Y ⋙ P)).ofIsoColimit (Cocone.ext (Iso.refl _) ?_)
  intro X
  let f : X ⟶ (CostructuredArrow.mk (h.counit.app Y) : CostructuredArrow L Y) :=
    CostructuredArrow.homMk ((h.homEquiv X.left Y) X.hom) (by
      -- The structure arrow of the terminal comma object is the counit.
      change L.map ((h.homEquiv X.left Y) X.hom) ≫ h.counit.app Y = X.hom
      simpa only [Adjunction.homEquiv_counit] using
        (h.homEquiv X.left Y).symm_apply_apply X.hom)
  have heq : (mkTerminalOfRightAdjoint R h Y).from X = f :=
    (mkTerminalOfRightAdjoint R h Y).hom_ext _ _
  rw [coconeOfDiagramTerminal_ι_app, heq, LeftExtension.coconeAt_ι_app]
  simp only [ofAdjunction, LeftExtension.mk_hom, Iso.refl_hom, Category.comp_id,
    Functor.comp_map, NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.associator_hom_app,
    Category.id_comp, Functor.whiskerRight_app, CostructuredArrow.proj_map]
  -- The pointwise cocone leg is the image of the adjoint transpose.
  change P.map ((h.homEquiv X.left Y) X.hom) =
    P.map (h.unit.app X.left) ≫ P.map (R.map X.hom)
  rw [h.homEquiv_unit, Functor.map_comp]

/-- Precomposition with the right adjoint realizes the left Kan extension at every object. -/
def ofAdjunctionIsPointwise : (ofAdjunction h P).IsPointwiseLeftKanExtension :=
  ofAdjunctionIsPointwiseAt h P

end CategoryTheory.Functor.LeftExtension
