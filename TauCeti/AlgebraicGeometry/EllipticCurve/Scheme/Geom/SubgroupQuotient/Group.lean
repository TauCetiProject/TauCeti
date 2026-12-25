/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.GroupScheme.CharZero
import TauCeti.AlgebraicGeometry.GroupScheme.TranslationQuotient
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# The group law on the quotient of an elliptic curve

The quotient of an elliptic curve by translations along a closed subscheme is a commutative group
scheme for the descended group law (`SubgroupQuotient.toCommGrp`), and the quotient projection is a
homomorphism (`SubgroupQuotient.projectionHom`). Its scheme-theoretic kernel is the closed subscheme
(`SubgroupQuotient.isPullback_subschemeι_projectionHom`). The projection is an isogeny
(`SubgroupQuotient.isIsogeny_projectionHom`) whose degree at a point of the base is the rank of the
closed subscheme there (`SubgroupQuotient.degree_projectionHom`). In characteristic zero it is étale
(`SubgroupQuotient.etale_π_of_charZero`).
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I)

/-- The commutative group law and homomorphism property of the quotient projection. -/
theorem exists_commGrpObj_isMonHom :
    let p : Over.mk E.structureMap ⟶ Over.mk Q.structureMap := Over.homMk Q.π Q.π_structureMap
    ∃ (_ : GrpObj (Over.mk Q.structureMap)), IsCommMonObj (Over.mk Q.structureMap) ∧
      IsMonHom p := by
  let p : Over.mk E.structureMap ⟶ Over.mk Q.structureMap := Over.homMk Q.π Q.π_structureMap
  have : Flat p.left := Q.flat
  have : Surjective p.left := Q.surjective
  have : LocallyOfFinitePresentation p.left := Q.locallyOfFinitePresentation
  exact GroupScheme.exists_commGrpObj_of_isKernelPair_rightTranslationAlong_of_flat _ p
    (isKernelPair_rightTranslationAlong_of_isKernelPair_left p Q.isKernelPair)

/-- The commutative group scheme structure induced on the quotient by translations. -/
noncomputable abbrev toCommGrp : CommGrp (Over S) where
  X := Over.mk Q.structureMap
  grp := Q.exists_commGrpObj_isMonHom.choose
  comm := Q.exists_commGrpObj_isMonHom.choose_spec.1

/-- The quotient projection as a homomorphism of commutative group schemes. -/
noncomputable def projectionHom : E.toCommGrp ⟶ Q.toCommGrp :=
  @CommGrp.homMk _ _ _ _ _ _ (Over.homMk Q.π Q.π_structureMap)
    Q.exists_commGrpObj_isMonHom.choose_spec.2

/-- Forgetting the group structures, the projection homomorphism is the quotient projection. -/
@[simp]
theorem projectionHom_left : Q.projectionHom.hom.hom.hom.left = Q.π := by
  exact congrArg Over.Hom.left
    (@CommGrp.homMk_hom_hom_hom _ _ _ _ E.toCommGrp Q.toCommGrp
      (Over.homMk Q.π Q.π_structureMap) Q.exists_commGrpObj_isMonHom.choose_spec.2)

/-- The origin of the descended group law is the image of the origin of the curve. -/
@[simp]
theorem toCommGrp_one_left : Q.toCommGrp.grp.one.left = Q.zero := by
  rw [← zero_π]
  -- the projection is a homomorphism for the chosen group law, so it preserves the origin
  simpa only [Over.comp_left, Over.homMk_left, one_left] using
    (congrArg Over.Hom.left Q.exists_commGrpObj_isMonHom.choose_spec.2.one_hom).symm

/-- The original subgroup is the scheme-theoretic kernel of the isogeny. -/
theorem isPullback_subschemeι_projectionHom :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) Q.projectionHom.hom.hom.hom.left
      Q.toCommGrp.grp.one.left := by
  rw [projectionHom_left, toCommGrp_one_left]
  exact Q.isPullback_subschemeι_π

/-- The quotient projection is an isogeny. -/
theorem isIsogeny_projectionHom : GroupScheme.IsIsogeny Q.projectionHom.hom := by
  rw [GroupScheme.isIsogeny_iff, projectionHom_left]
  exact ⟨Q.isFinite, Q.flat, Q.surjective⟩

/-- If the residue fields of the base have characteristic zero, the quotient projection is étale. -/
theorem etale_π_of_charZero (hS : ∀ s : S, CharZero (S.residueField s)) : Etale Q.π := by
  have : LocallyOfFinitePresentation Q.projectionHom.hom.hom.hom.left := by
    rw [projectionHom_left]
    exact Q.locallyOfFinitePresentation
  simpa only [projectionHom_left] using Q.isIsogeny_projectionHom.etale_of_charZero hS

/-- The degree of the quotient projection at a point of the base is the rank of the subgroup
scheme there. -/
theorem degree_projectionHom (s : S) :
    GroupScheme.degree Q.projectionHom.hom s = (I.subschemeι ≫ E.structureMap).finrank s := by
  have := Q.isIsogeny_projectionHom.isFinite
  have := Q.isIsogeny_projectionHom.flat
  rw [GroupScheme.degree_eq_finrank]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ Q.isPullback_subschemeι_projectionHom s).symm

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
