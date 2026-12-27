/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented

/-!
# Abelian varieties representing Picard-zero functors

A supplied proper, geometrically integral Picard-zero representative is an abelian variety
with the group law induced by tensor product of rigidified line bundles.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {k : Type u} [Field k] {G P : Over (Spec (.of k))}
  [MonObj G] [IsProper P.hom] [GeometricallyIntegral P.hom]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)

/-- A proper geometrically integral Picard-zero representative, equipped with the group law
induced by tensor product of rigidified line bundles. -/
def representedPicardZero : AbelianVariety k := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  exact ⟨P, inferInstance, inferInstance, inferInstance⟩

/-- The underlying object over `Spec k` is the original representative. -/
@[simp]
theorem representedPicardZero_toOver : hP.representedPicardZero.toOver = P := (rfl)

/-- The underlying scheme of the bundled Picard-zero representative. -/
@[simp]
theorem representedPicardZero_toScheme : hP.representedPicardZero.toScheme = P.left := (rfl)

/-- The bundled group law is the one induced by representability. -/
theorem commGrpMk_representedPicardZero_toOver :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    CommGrp.mk hP.representedPicardZero.toOver = CommGrp.mk P := (rfl)

/-- The bundled abelian variety still represents the given Picard-zero functor. -/
def representedPicardZeroRepresentableBy :
    (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy
      hP.representedPicardZero.toOver := hP

/-- The bundled representative classifies the same morphisms as the original representative. -/
@[simp]
theorem representedPicardZeroRepresentableBy_homEquiv' {T : Over (Spec (.of k))}
    (a : T ⟶ hP.representedPicardZero.toOver) :
    hP.representedPicardZeroRepresentableBy.homEquiv' a =
      hP.homEquiv' (a ≫ eqToHom hP.representedPicardZero_toOver) := by
  exact congrArg hP.homEquiv' (Category.comp_id (a : T ⟶ P)).symm

end

end CategoryTheory.Functor.RepresentableBy
