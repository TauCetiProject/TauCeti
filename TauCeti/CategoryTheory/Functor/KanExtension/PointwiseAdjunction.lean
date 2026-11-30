/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Adjunction.Comma
public import TauCeti.CategoryTheory.Adjunction.Whiskering

/-!
# Pointwise left Kan extension along a left adjoint

The terminal object of each comma category is given by the counit, so precomposition
with the right adjoint realizes the pointwise Kan extension.
-/

public section

open CategoryTheory Functor Limits

namespace CategoryTheory.Adjunction

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) (P : C ⥤ A)

/-- Precomposition with a right adjoint gives a left extension along the left adjoint. -/
def leftExtension : LeftExtension L P :=
  LeftExtension.mk (R ⋙ P) (h.whiskerRightUnit P)

/-- The underlying functor is precomposition with the right adjoint. -/
@[simp]
theorem leftExtension_right : (leftExtension h P).right = R ⋙ P := by
  unfold leftExtension
  rfl

/-- The universal map is induced by the unit at every source object. -/
@[simp]
theorem leftExtension_hom_app (X : C) :
    (leftExtension h P).hom.app X = P.map (h.unit.app X) ≫
      eqToHom (congrArg (fun F : D ⥤ A ↦ F.obj (L.obj X)) (leftExtension_right h P).symm) := by
  simp [leftExtension]

/-- The left extension given by a right adjoint is a pointwise left Kan extension. -/
def leftExtensionIsPointwiseAt (Y : D) :
    (leftExtension h P).IsPointwiseLeftKanExtensionAt Y := by
  refine (colimitOfDiagramTerminal (mkTerminalOfRightAdjoint R h Y)
    (CostructuredArrow.proj L Y ⋙ P)).ofIsoColimit (Cocone.ext (Iso.refl _) ?_)
  intro X
  rw [coconeOfDiagramTerminal_ι_app, LeftExtension.coconeAt_ι_app]
  simp [mkTerminalOfRightAdjoint, IsTerminal.from, leftExtension, Adjunction.homEquiv_unit]

/-- Precomposition with the right adjoint realizes the left Kan extension at every object. -/
def leftExtensionIsPointwise : (leftExtension h P).IsPointwiseLeftKanExtension :=
  leftExtensionIsPointwiseAt h P

end CategoryTheory.Adjunction
