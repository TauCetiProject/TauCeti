/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Translation
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# A pointed Weierstrass model of a smooth genus-one curve

A smooth proper geometrically connected curve of genus one over a field, with a rational point, is
an elliptic curve: it is isomorphic to the projective model of an elliptic Weierstrass equation
(`exists_iso_projModel_of_genus_eq_one`), by an isomorphism that sends the point to the origin
(`nonempty_pointedWeierstrassAtlas_of_genus_eq_one`).

The rational point provides a place of degree one of the function field. Riemann–Roch supplies
generators with poles of orders two and three there, and they satisfy a Weierstrass equation. The
equation is elliptic because the curve is smooth
(`WeierstrassCurve.isElliptic_of_algEquiv_functionField`), over imperfect fields too. The
isomorphism of function fields extends to one of regular proper curves.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Propositions 6.1.2 and 6.1.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- A smooth proper geometrically connected curve of genus one over a field, with a rational point,
is isomorphic to the projective model of an elliptic Weierstrass curve. -/
theorem exists_iso_projModel_of_genus_eq_one (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : X.genus k = 1) (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (e : X ≅ W.projModel),
      e.hom.IsOver (Spec (.of k)) := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral X :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  have := isDiscreteValuationRing_stalk_of_smooth (X := X) k
  let p : CodimensionOnePoint X := ⟨_, Scheme.IsCurveOver.coheight_section_eq_one k hs⟩
  let P := X.toPlace (k := k) (p : X)
  have hP : P.degree = 1 := by
    rw [show P = X.toPlace (k := k) (p : X) from rfl, Scheme.toPlace_degree_eq_residueDegree]
    exact residueDegree_eq_one_of_section hs _
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  have hgF : genus k X.functionField = 1 := X.genus_eq_genus_functionField_of_smooth.symm.trans hg
  obtain ⟨W, x, y, h⟩ := P.exists_isWeierstrassCoordinates_of_genus_eq_one hF
    (P.isIntegrallyClosedIn_of_degree_eq_one hP) hgF hP
  let a := W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x
    (h.adjoin_eq_top hF hP)
  have : W.IsElliptic := W.isElliptic_of_algEquiv_functionField hgF a
  let e := W.projModelFunctionFieldBaseAlgEquiv.trans a
  exact ⟨W, inferInstance, Scheme.isoOfFunctionFieldAlgEquiv
    (Scheme.IsCurveOver.valuationRing_stalk k X) (Scheme.IsCurveOver.valuationRing_stalk k _) e,
    inferInstance⟩

/-- A smooth proper geometrically connected curve of genus one over a field, with a rational point
`s`, has a pointed Weierstrass atlas with origin `s`: it is an elliptic curve. -/
theorem nonempty_pointedWeierstrassAtlas_of_genus_eq_one (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : X.genus k = 1) (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    Nonempty (PointedWeierstrassAtlas (X ↘ Spec (.of k)) s) := by
  obtain ⟨W, _, e, he⟩ := exists_iso_projModel_of_genus_eq_one k X hg s hs
  obtain ⟨e', he', h0⟩ := W.exists_pointed_iso_projModel_of_iso _ s hs e he.comp_over
  exact ⟨{
    index := PUnit
    chart _ := .ofIsPullback (𝟙 _) W e'.inv (.of_horiz_isIso ⟨by simp [← he']⟩) (by simp [← h0])
    covers z := ⟨PUnit.unit, z, rfl⟩ }⟩

end TauCeti.AlgebraicGeometry
