/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Birational.AlgHom
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Translation
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# A pointed Weierstrass model of a genus-one curve

A smooth proper geometrically connected curve of genus one over a field, with a rational point, is
an elliptic curve: it is isomorphic to the projective model of an elliptic Weierstrass equation
(`exists_iso_projModel_of_genus_eq_one`), by an isomorphism that sends the point to the origin
(`nonempty_pointedWeierstrassAtlas_of_genus_eq_one`). If `2` and `3` are invertible in the field, a
regular proper curve of genus one with a rational point has such a model too, without assuming that
it is smooth
(`RegularProperCurveCat.exists_iso_projModel_of_genus_eq_one_of_two_ne_zero_of_three_ne_zero`).

The rational point provides a place of degree one of the function field. Riemann–Roch supplies
generators with poles of orders two and three there, and they satisfy a Weierstrass equation. The
equation is elliptic because the curve is smooth
(`WeierstrassCurve.isElliptic_of_algEquiv_functionField`), over imperfect fields too. If `2` and `3`
are invertible, it is elliptic because a singular one would have a rational singular point and the
genus would be zero
(`TauCeti.Place.IsWeierstrassCoordinates.isElliptic_of_two_ne_zero_of_three_ne_zero`). The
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

/-- A regular proper curve of genus one with a rational point is isomorphic to the projective model
of an elliptic Weierstrass curve, if every Weierstrass equation of its function field, for
coordinates at a place of degree one, is elliptic. -/
private theorem exists_iso_projModel_of_forall_isElliptic {k : Type u} [Field k]
    (X : RegularProperCurveCat k) (hg : X.toScheme.genus k = 1) (s : Spec (.of k) ⟶ X.toScheme)
    (hs : s ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _)
    (hell : ∀ (W : WeierstrassCurve k) (P : Place k X.toScheme.functionField) (x y),
      genus k X.toScheme.functionField = 1 → P.degree = 1 → P.IsWeierstrassCoordinates W x y →
        W.IsElliptic) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (e : X.toScheme ≅ W.projModel),
      e.hom.IsOver (Spec (.of k)) := by
  classical
  have := X.isDiscreteValuationRing_stalk
  let p : CodimensionOnePoint X.toScheme := ⟨_, Scheme.IsCurveOver.coheight_section_eq_one k hs⟩
  let P := X.toScheme.toPlace (k := k) (p : X.toScheme)
  have hP : P.degree = 1 := by
    rw [show P = X.toScheme.toPlace (k := k) (p : X.toScheme) from rfl,
      Scheme.toPlace_degree_eq_residueDegree]
    exact residueDegree_eq_one_of_section hs _
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := X.toScheme)
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have : IsNoetherian X.toScheme := Scheme.IsCurveOver.isNoetherian k X.toScheme
  have : X.toScheme.IsSeparated :=
    Scheme.IsSeparated.of_isSeparated (X.toScheme ↘ Spec (.of k))
  have hgF : genus k X.toScheme.functionField = 1 :=
    (SchemeWeilDivisor.genus_eq_genus_functionField
      (Scheme.IsCurveOver.valuativeCriterion_existence k X.toScheme)
      (Scheme.IsCurveOver.coheight_le_one (k := k)) hF hex).symm.trans hg
  obtain ⟨W, x, y, h⟩ := P.exists_isWeierstrassCoordinates_of_genus_eq_one hF hex hgF hP
  have : W.IsElliptic := hell W P x y hgF hP h
  let e := W.projModelFunctionFieldBaseAlgEquiv.trans
    (W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x
      (h.adjoin_eq_top hF hP))
  exact ⟨W, inferInstance, Scheme.isoOfFunctionFieldAlgEquiv
    (Scheme.IsCurveOver.valuationRing_stalk k _) (Scheme.IsCurveOver.valuationRing_stalk k _) e,
    inferInstance⟩

/-- **A regular proper curve of genus one with a rational point is an elliptic curve**, if `2` and
`3` are invertible in the base field: it is isomorphic to the projective model of an elliptic
Weierstrass curve. The base field need not be perfect. -/
theorem RegularProperCurveCat.exists_iso_projModel_of_genus_eq_one_of_two_ne_zero_of_three_ne_zero
    {k : Type u} [Field k] (X : RegularProperCurveCat k) (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (hg : X.toScheme.genus k = 1) (s : Spec (.of k) ⟶ X.toScheme)
    (hs : s ≫ (X.toScheme ↘ Spec (.of k)) = 𝟙 _) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (e : X.toScheme ≅ W.projModel),
      e.hom.IsOver (Spec (.of k)) :=
  exists_iso_projModel_of_forall_isElliptic X hg s hs fun _ _ _ _ hgF hP h ↦
    h.isElliptic_of_two_ne_zero_of_three_ne_zero (Scheme.IsCurveOver.isFunctionField (k := k)) hP
      (by simp [hgF]) h2 h3

/-- A smooth proper geometrically connected curve of genus one over a field, with a rational point,
is isomorphic to the projective model of an elliptic Weierstrass curve. -/
theorem exists_iso_projModel_of_genus_eq_one (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : X.genus k = 1) (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (e : X ≅ W.projModel),
      e.hom.IsOver (Spec (.of k)) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral X :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  have := isDiscreteValuationRing_stalk_of_smooth (X := X) k
  exact exists_iso_projModel_of_forall_isElliptic (.of X) hg s hs fun W _ _ _ hgF hP h ↦
    W.isElliptic_of_algEquiv_functionField (X := X) hgF <|
      W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x
        (h.adjoin_eq_top (Scheme.IsCurveOver.isFunctionField (k := k)) hP)

/-- A smooth proper geometrically connected curve of genus one over a field, with a rational point
`s`, has a pointed Weierstrass atlas with origin `s`: it is an elliptic curve. -/
theorem nonempty_pointedWeierstrassAtlas_of_genus_eq_one (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : X.genus k = 1) (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    Nonempty (PointedWeierstrassAtlas (X ↘ Spec (.of k)) s) := by
  obtain ⟨W, _, e, he⟩ := exists_iso_projModel_of_genus_eq_one k X hg s hs
  exact W.nonempty_pointedWeierstrassAtlas_of_iso hs e (by rw [← W.over_projModel, he.comp_over])

end TauCeti.AlgebraicGeometry
