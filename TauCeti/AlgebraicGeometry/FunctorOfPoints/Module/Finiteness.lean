/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Affine

/-!
# Finiteness of modules over functors of points

`Module.IsFinite` and `Module.IsFinitePresentation` require finite generation and
finite presentation, respectively, at every point. On a corepresentable functor,
`Module.isFinite_iff_affine` and `Module.isFinitePresentation_iff_affine` test these
conditions on the module given by `moduleCorepresentableEquiv`, at the universal point.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints.Module

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
  {B : CommAlgCat.{u} R}

/-- A module over `F` is finite if its value at every point is a finitely generated
module over the corresponding test algebra. -/
structure IsFinite (M : Module F) : Prop where
  /-- Finite generation of the value at a point `x` over the test algebra `A`. -/
  finite {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : _root_.Module.Finite A (M.obj x)

/-- A module over `F` is finitely presented if its value at every point is a finitely
presented module over the corresponding test algebra. -/
structure IsFinitePresentation (M : Module F) : Prop where
  /-- Finite presentation of the value at a point `x` over the test algebra `A`. -/
  finitePresentation {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    _root_.Module.FinitePresentation A (M.obj x)

/-- Finite generation on the functor corepresented by `B` is equivalent to finite
generation over `B` at the universal point. -/
theorem isFinite_iff_affine (M : Module (yoneda.obj (op B))) :
    M.IsFinite ↔ _root_.Module.Finite B ((moduleCorepresentableEquiv B).functor.obj M) := by
  rw [moduleCorepresentableEquiv_functor, evalUniversal_obj]
  refine ⟨fun h ↦ h.finite (𝟙 (op B)), fun h ↦ ⟨?_⟩⟩
  intro A x
  let : _root_.Module.Finite B (M.obj (𝟙 (op B))) := h
  exact _root_.Module.Finite.equiv (M.universalBaseChange x).toLinearEquiv

/-- Finite presentation on the functor corepresented by `B` is equivalent to finite
presentation over `B` at the universal point. -/
theorem isFinitePresentation_iff_affine (M : Module (yoneda.obj (op B))) :
    M.IsFinitePresentation ↔
      _root_.Module.FinitePresentation B ((moduleCorepresentableEquiv B).functor.obj M) := by
  rw [moduleCorepresentableEquiv_functor, evalUniversal_obj]
  refine ⟨fun h ↦ h.finitePresentation (𝟙 (op B)), fun h ↦ ⟨?_⟩⟩
  intro A x
  let : _root_.Module.FinitePresentation B (M.obj (𝟙 (op B))) := h
  let : Algebra B A := (x.unop.hom : B →+* A).toAlgebra
  have e := ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := A) (M.obj (𝟙 (op B)))
  exact (e.symm ≪≫ M.universalBaseChange x).toLinearEquiv.finitePresentation_iff.mp inferInstance

end TauCeti.FunctorOfPoints.Module
