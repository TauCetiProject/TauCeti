/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.CategoryTheory.Comma.Over.Components

/-!
# Classifying spaces of comma categories over a slice

When the composite-arrow functor is a left adjoint, the pointwise indexing category
has the homotopy type of the discrete category of arrows to the slice base. This
applies whenever the functor to the slice is a right adjoint, in particular when it is
an equivalence.
-/

public section

universe u v

open Opposite TauCeti.CategoryTheory

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {A : Type v} [Category.{v} A] {X : C}
  (F : A ⥤ Over X) (Y : C) [(costructuredArrowToDiscrete F Y).IsLeftAdjoint]

/-- The component labels give a homotopy equivalence to the discrete space of arrows. -/
noncomputable def commaClassifyingSpaceHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      (classifyingSpace (CostructuredArrow (F ⋙ forget X).op (op Y)))
      (classifyingSpace (Discrete (Y ⟶ X))) :=
  Adjunction.classifyingSpaceHomotopyEquiv
    (Adjunction.ofIsLeftAdjoint (costructuredArrowToDiscrete F Y))

/-- The forward map is induced by the composite-arrow functor. -/
@[simp]
lemma commaClassifyingSpaceHomotopyEquiv_apply
    (x : classifyingSpace (CostructuredArrow (F ⋙ forget X).op (op Y))) :
    commaClassifyingSpaceHomotopyEquiv F Y x =
      (costructuredArrowToDiscrete F Y).classifyingSpaceMap x :=
  Adjunction.classifyingSpaceHomotopyEquiv_apply _ _

/-- The comparison commutes with precomposition on the discrete space of arrows. -/
lemma commaClassifyingSpaceHomotopyEquiv_naturality {Z : C} (g : Z ⟶ Y)
    [(costructuredArrowToDiscrete F Z).IsLeftAdjoint]
    (x : classifyingSpace (CostructuredArrow (F ⋙ forget X).op (op Y))) :
    commaClassifyingSpaceHomotopyEquiv F Z
      ((CostructuredArrow.map (S := (F ⋙ forget X).op) g.op).classifyingSpaceMap x) =
    (Discrete.functor (fun f : Y ⟶ X ↦ Discrete.mk (g ≫ f))).classifyingSpaceMap
      (commaClassifyingSpaceHomotopyEquiv F Y x) := by
  have h := congrArg Functor.classifyingSpaceMap
    (costructuredArrowMap_comp_costructuredArrowToDiscrete F Y g)
  rw [Functor.classifyingSpaceMap_comp, Functor.classifyingSpaceMap_comp] at h
  rw [commaClassifyingSpaceHomotopyEquiv_apply, commaClassifyingSpaceHomotopyEquiv_apply]
  exact ConcreteCategory.congr_hom h x

end CategoryTheory.Over
