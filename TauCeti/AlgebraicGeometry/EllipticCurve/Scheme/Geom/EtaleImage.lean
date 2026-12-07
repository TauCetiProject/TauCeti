/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Geometry of finite étale images of elliptic curves

A finite étale quotient of an elliptic curve over a scheme is smooth, proper and has
geometrically integral fibres. If the quotient carries a group law, these properties give an
abelian scheme of relative dimension one.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

variable {S Q : Scheme.{u}} (E : EllipticCurveGeom S) (q : E.carrier ⟶ Q)
  (π : Q ⟶ S) (hq : q ≫ π = E.structureMap) [Etale q] [Surjective q]

include hq

/-- An étale surjective image of an elliptic curve is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_of_etale_cover : SmoothOfRelativeDimension 1 π := by
  have : SmoothOfRelativeDimension 1 (q ≫ π) := by rw [hq]; infer_instance
  have : Smooth (q ≫ π) := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFinitePresentation π := .of_comp_surjective q π
  exact SmoothOfRelativeDimension.of_comp_surjective (m := 0) q π

/-- A finite étale surjective image of an elliptic curve is proper. -/
theorem isProper_of_finite_etale_cover [IsFinite q] : IsProper π := by
  have : IsProper (q ≫ π) := by rw [hq]; infer_instance
  have : IsSeparated π := .of_comp_surjective q π
  have := E.smoothOfRelativeDimension_of_etale_cover q π hq
  have := SmoothOfRelativeDimension.smooth 1 π
  exact IsProper.of_comp_surjective q π

/-- An étale surjective image of an elliptic curve has geometrically integral fibres. -/
theorem geometricallyIntegral_of_etale_cover : GeometricallyIntegral π := by
  have : GeometricallyConnected (q ≫ π) := by rw [hq]; infer_instance
  have : GeometricallyConnected π := .of_comp_surjective q π
  have := E.smoothOfRelativeDimension_of_etale_cover q π hq
  have := SmoothOfRelativeDimension.smooth 1 π
  infer_instance

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
