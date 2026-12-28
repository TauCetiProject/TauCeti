/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Product.Represented

/-!
# Pullback of represented Picard-zero functors along product projections

For the product representative of two proper geometrically integral monoid schemes over a
field, pullback along either projection is inclusion into the corresponding axis of the
product of representatives.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonoidalCategory MonObj
  Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace CategoryTheory.Functor.RepresentableBy

variable {K : Type u} [Field K] {A B P Q : Over (Spec (.of K))} [MonObj A] [MonObj B]
  (hP : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Q)
  [IsProper A.hom] [GeometricallyIntegral A.hom] [IsProper B.hom] [GeometricallyIntegral B.hom]

/-- Pullback along the first projection is the first axis inclusion of the representatives. -/
@[simp]
theorem rigidifiedPicardZeroPullbackMap_fst :
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    (hP.rigidifiedPicardZeroProductRepresentableBy hQ).rigidifiedPicardZeroPullbackMap
      hP (fst A B) = lift (𝟙 P) (1 : P ⟶ Q) := by
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  apply (hP.rigidifiedPicardZeroProductRepresentableBy hQ).homEquiv'.injective
  rw [homEquiv'_rigidifiedPicardZeroPullbackMap,
    rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply]
  have h : hQ.homEquiv' (1 : P ⟶ Q) = (1 : (rigidifiedPicardZeroFunctor B).obj (op P)) :=
    hQ.homEquiv'_one (F := (rigidifiedPicardZeroFunctor B ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat) P
  rw [rigidifiedPicardZeroProductPullback_apply, lift_fst, lift_snd, h, map_one, _root_.mul_one]

/-- Pullback along the second projection is the second axis inclusion of the representatives. -/
@[simp]
theorem rigidifiedPicardZeroPullbackMap_snd :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (hP.rigidifiedPicardZeroProductRepresentableBy hQ).rigidifiedPicardZeroPullbackMap
      hQ (snd A B) = lift (1 : Q ⟶ P) (𝟙 Q) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  apply (hP.rigidifiedPicardZeroProductRepresentableBy hQ).homEquiv'.injective
  rw [homEquiv'_rigidifiedPicardZeroPullbackMap,
    rigidifiedPicardZeroProductRepresentableBy_homEquiv'_apply]
  have h : hP.homEquiv' (1 : Q ⟶ P) = (1 : (rigidifiedPicardZeroFunctor A).obj (op Q)) :=
    hP.homEquiv'_one (F := (rigidifiedPicardZeroFunctor A ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat) Q
  rw [rigidifiedPicardZeroProductPullback_apply, lift_fst, lift_snd, h, map_one, _root_.one_mul]

end CategoryTheory.Functor.RepresentableBy
