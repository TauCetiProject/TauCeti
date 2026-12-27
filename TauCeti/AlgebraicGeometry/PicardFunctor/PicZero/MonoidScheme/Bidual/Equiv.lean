/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.UniversalBundle

/-! # Classification by the switched Poincaré bundle

When the bidual morphism is invertible, the switched family classifies rigidified Picard-zero
classes of the dual on every test scheme. The forward map restricts the switched family, and the
inverse takes the representing point of a class back along the inverse bidual morphism.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj Opposite TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {S : Scheme.{u}} {G P Q : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)
  [IsIso (hP.rigidifiedPicardZeroBidualMap hQ)]

/-- The classification equivalence for the switched universal family on a test scheme `T`. -/
noncomputable def rigidifiedPicardZeroBidualEquiv (T : Over S) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (T ⟶ G) ≃ (rigidifiedPicardZeroFunctor P).obj (op T) := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  exact (asIso (hP.rigidifiedPicardZeroBidualMap hQ)).homToEquiv.trans hQ.homEquiv'

/-- Evaluation is restriction of the switched universal family along the test point. -/
@[simp]
theorem rigidifiedPicardZeroBidualEquiv_apply {T : Over S} (a : T ⟶ G) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    hP.rigidifiedPicardZeroBidualEquiv hQ T a = (rigidifiedPicardZeroFunctor P).map a.op
      (hQ.homEquiv' (hP.rigidifiedPicardZeroBidualMap hQ)) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  -- The hom-set equivalence acts first by postcomposition with the bidual map.
  change hQ.homEquiv' (a ≫ hP.rigidifiedPicardZeroBidualMap hQ) = _
  rw [hP.homEquiv'_comp_rigidifiedPicardZeroBidualMap,
    hP.homEquiv'_rigidifiedPicardZeroBidualMap]

/-- The inverse classifies a bundle by its represented point, followed by inverse biduality. -/
theorem rigidifiedPicardZeroBidualEquiv_symm_apply {T : Over S} :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    ∀ L : (rigidifiedPicardZeroFunctor P).obj (op T),
      (hP.rigidifiedPicardZeroBidualEquiv hQ T).symm L =
        hQ.homEquiv'.symm L ≫ CategoryTheory.inv (hP.rigidifiedPicardZeroBidualMap hQ) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  intro L
  rfl

end CategoryTheory.Functor.RepresentableBy
