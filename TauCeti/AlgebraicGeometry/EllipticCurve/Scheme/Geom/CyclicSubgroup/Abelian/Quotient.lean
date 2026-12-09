/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.Group
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension

/-!
# The abelian scheme quotient of an elliptic curve

Over a base where `N` is invertible, the scheme quotient by translations along a closed subscheme,
lying over multiplication by `N`, is with its descended commutative group law an abelian scheme of
relative dimension one.
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.CyclicQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} {N : ℕ}
  (Q : E.CyclicQuotient I N)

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
