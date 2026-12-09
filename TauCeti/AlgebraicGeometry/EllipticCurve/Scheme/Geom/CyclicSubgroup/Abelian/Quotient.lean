/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Group
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# The abelian scheme quotient of an elliptic curve

The scheme quotient by a cyclic subgroup of order `N` carries the descended commutative
group law. Its projection is an isogeny of degree `N` with the prescribed scheme-theoretic
kernel. Over a base where `N` is invertible the quotient is an abelian scheme of relative
dimension one.
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.CyclicQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} {N : ℕ}
  (Q : E.CyclicQuotient I N) (h : E.IsCyclicSubgroup I N)

/-- The commutative group law and homomorphism property of the quotient projection. -/
theorem exists_grpObj_isMonHom :
    let p : Over.mk E.structureMap ⟶ Over.mk Q.structureMap := Over.homMk Q.π Q.π_structureMap
    ∃ (_ : GrpObj (Over.mk Q.structureMap)), IsCommMonObj (Over.mk Q.structureMap) ∧
      IsMonHom p := by
  let p : Over.mk E.structureMap ⟶ Over.mk Q.structureMap := Over.homMk Q.π Q.π_structureMap
  have : Flat p.left := Q.flat
  have : Surjective p.left := Q.surjective
  have : LocallyOfFinitePresentation p.left := Q.locallyOfFinitePresentation
  exact exists_quotientGrpObj p Q.isKernelPair

/-- The commutative group scheme structure induced on the quotient by translations. -/
noncomputable abbrev toCommGrp : CommGrp (Over S) where
  X := Over.mk Q.structureMap
  grp := Q.exists_grpObj_isMonHom.choose
  comm := Q.exists_grpObj_isMonHom.choose_spec.1

/-- The quotient projection as a homomorphism of commutative group schemes. -/
noncomputable def projectionHom : E.toCommGrp ⟶ Q.toCommGrp :=
  @CommGrp.homMk _ _ _ _ _ _ (Over.homMk Q.π Q.π_structureMap)
    Q.exists_grpObj_isMonHom.choose_spec.2

@[simp]
theorem projectionHom_left : Q.projectionHom.hom.hom.hom.left = Q.π := by
  exact congrArg Over.Hom.left
    (@CommGrp.homMk_hom_hom_hom _ _ _ _ E.toCommGrp Q.toCommGrp
      (Over.homMk Q.π Q.π_structureMap) Q.exists_grpObj_isMonHom.choose_spec.2)

/-- The origin of the descended group law is the image of the origin of the curve. -/
@[simp]
theorem toCommGrp_one_left : Q.toCommGrp.grp.one.left = Q.zero := by
  rw [← zero_π]
  -- the projection is a homomorphism for the chosen group law, so it preserves the origin
  simpa only [Over.comp_left, Over.homMk_left, one_left] using
    (congrArg Over.Hom.left Q.exists_grpObj_isMonHom.choose_spec.2.one_hom).symm

/-- The original subgroup is the scheme-theoretic kernel of the isogeny. -/
theorem isPullback_subschemeι_projectionHom :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) Q.projectionHom.hom.hom.hom.left
      Q.toCommGrp.grp.one.left := by
  rw [projectionHom_left, toCommGrp_one_left]
  exact Q.isPullback_subschemeι_π

include h in
/-- Projection to the quotient by an order-`N` cyclic subgroup is an isogeny of degree `N`. -/
theorem isogenyOfDegree_projectionHom : GroupScheme.IsogenyOfDegree Q.projectionHom.hom N where
  isIsogeny := by
    rw [GroupScheme.isIsogeny_iff, projectionHom_left]
    exact ⟨Q.isFinite, Q.flat, Q.surjective⟩
  degree_eq s := by
    have : IsFinite Q.projectionHom.hom.hom.hom.left := by
      rw [projectionHom_left]
      exact Q.isFinite
    have : Flat Q.projectionHom.hom.hom.hom.left := by
      rw [projectionHom_left]
      exact Q.flat
    rw [GroupScheme.degree_eq_finrank, projectionHom_left]
    exact Q.finrank_π_eq h _

variable (hn : ∀ s : S, (N : S.residueField s) ≠ 0)

-- exposed, like `AbelianScheme.baseChange`: `toAbelianScheme_zeroSection` and the base-change
-- comparison are only well typed if the underlying scheme is `Q.carrier` by definition
/-- At invertible level, the quotient with its descended group law is an abelian scheme. -/
@[expose] noncomputable def toAbelianScheme : AbelianScheme S where
  toOver := Q.toCommGrp.X
  grpObj := Q.toCommGrp.grp
  isProper := Q.isProper_structureMap hn
  smooth := by
    have := Q.smoothOfRelativeDimension_structureMap hn
    exact SmoothOfRelativeDimension.smooth 1 Q.structureMap
  geometricallyConnected := by
    have := Q.geometricallyIntegral_structureMap hn
    exact inferInstanceAs (GeometricallyConnected Q.structureMap)

/-- The quotient abelian scheme is the quotient, as a scheme over `S`. -/
@[simp]
theorem toAbelianScheme_toOver : (Q.toAbelianScheme hn).toOver = Over.mk Q.structureMap :=
  (rfl)

/-- The zero section of the quotient abelian scheme is the image of the zero section of `E`. -/
@[simp]
theorem toAbelianScheme_zeroSection : (Q.toAbelianScheme hn).zeroSection = Q.zero :=
  Q.toCommGrp_one_left

/-- Every fibre of the quotient abelian scheme has dimension one. -/
@[simp]
theorem relativeDimension_toAbelianScheme (s : S) :
    (Q.toAbelianScheme hn).relativeDimension s = 1 := by
  refine ((Q.toAbelianScheme hn).smoothOfRelativeDimension_iff 1).mp ?_ s
  rw [toAbelianScheme_toOver]
  exact Q.smoothOfRelativeDimension_structureMap hn

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.CyclicQuotient
