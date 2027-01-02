/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.Image.Normalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FunctionField

/-!
# The morphism from a curve to a plane cubic given by a solution of its equation

Let `W` be a Weierstrass curve over a field `k`, and `X` a regular curve over `k`. A solution
`(x, y)` of the Weierstrass equation in the function field `k(X)`, with `x` transcendental over
`k`, gives a `k`-embedding `k(W) → k(X)` sending the generic point to `(x, y)`
(`WeierstrassCurve.Affine.functionFieldLift`), and hence, since `X` is a regular curve and the
projective cubic `E` of `W` is proper, a morphism `X ⟶ E` and a morphism `X ⟶ ℙ²` through the
closed immersion `E ⟶ ℙ²`. This is how an explicit map from a curve to a plane cubic, written
in coordinates as `P ↦ [x(P) : y(P) : 1]`, is constructed; the cubic `W` may be singular.

The scheme-theoretic image of the morphism to the plane is `E`, and its rational functions
pulled back to `X` are exactly the subfield `k(x, y)`. In the factorization `X ⟶ E^ν ⟶ E` through
the normalization of the image, the first factor therefore has degree `[k(X) : k(x, y)]`.

## Main definitions

* `WeierstrassCurve.projModelHomOfEquation`: the morphism `X ⟶ E` defined by a solution `(x, y)`.
* `WeierstrassCurve.planeHomOfEquation`: its composite with the inclusion of `E` in the plane.

## Main results

* `WeierstrassCurve.fieldRange_functionFieldMap_projModelHomOfEquation`: the pulled-back rational
  functions are `k(x, y)`.
* `WeierstrassCurve.ker_planeHomOfEquation`: the scheme-theoretic image of the morphism to the
  plane is the cubic.
* `WeierstrassCurve.fieldRange_functionFieldMap_of_comp_fromNormalization_eq_toImage`: the factor
  through the normalization of the image pulls back the rational functions of `k(x, y)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition I.6.8 and
  Corollary I.6.12.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

namespace WeierstrassCurve

variable {k : Type u} [Field k] (W : WeierstrassCurve k) {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {x y : X.functionField} (hxy : (W.baseChange X.functionField).toAffine.Equation x y)
  (hx : Transcendental k x)

/-- **The morphism to a projective Weierstrass cubic defined by a solution of its equation**: for
a regular curve `X` over `k` and a solution `(x, y)` in `k(X)` of the equation of `W` with `x`
transcendental over `k`, the `k`-morphism `X ⟶ E` to the projective cubic whose pullback on
rational functions sends the generic point of `E` to `(x, y)`. -/
noncomputable def projModelHomOfEquation : X ⟶ W.projModel :=
  Scheme.homOfFunctionFieldAlgHom (Scheme.IsCurveOver.valuationRing_stalk k X)
    ((W.toAffine.functionFieldLift hxy hx).comp W.projModelFunctionFieldBaseAlgEquiv.toAlgHom)

instance : (W.projModelHomOfEquation hxy hx).IsOver (Spec (.of k)) := by
  unfold projModelHomOfEquation
  infer_instance

instance : IsDominant (W.projModelHomOfEquation hxy hx) := by
  unfold projModelHomOfEquation
  infer_instance

/-- The pullback of rational functions along `WeierstrassCurve.projModelHomOfEquation` is the
embedding `k(W) → k(X)` at `(x, y)`, through the identification of the function field of the
projective cubic with `k(W)`. -/
@[simp]
theorem functionFieldMap_projModelHomOfEquation (z : W.projModel.functionField) :
    (W.projModelHomOfEquation hxy hx).functionFieldMap z =
      W.toAffine.functionFieldLift hxy hx (W.projModelFunctionFieldEquiv z) := by
  simp [projModelHomOfEquation]

/-- The rational functions pulled back along `WeierstrassCurve.projModelHomOfEquation` are those
of the subfield `k(x, y)`. -/
theorem fieldRange_functionFieldMap_projModelHomOfEquation :
    (W.projModelHomOfEquation hxy hx).functionFieldMap.hom.fieldRange = k⟮x, y⟯.toSubfield := by
  rw [← WeierstrassCurve.Affine.fieldRange_functionFieldLift hxy hx, AlgHom.fieldRange_toSubfield]
  apply SetLike.coe_injective
  have : ⇑(W.projModelHomOfEquation hxy hx).functionFieldMap.hom =
      W.toAffine.functionFieldLift hxy hx ∘ W.projModelFunctionFieldEquiv := by
    ext z
    exact W.functionFieldMap_projModelHomOfEquation hxy hx z
  rw [RingHom.coe_fieldRange, RingHom.coe_fieldRange, this]
  exact W.projModelFunctionFieldEquiv.surjective.range_comp _

/-- **The morphism to the plane defined by a solution of a Weierstrass equation**: the composite of
`WeierstrassCurve.projModelHomOfEquation` with the closed immersion of the projective cubic into
the projective plane `Proj k[X, Y, Z]`, written in coordinates as `P ↦ [x(P) : y(P) : 1]`. -/
noncomputable def planeHomOfEquation : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  W.projModelHomOfEquation hxy hx ≫ W.toProjective.homogeneousIdeal.projι

/-- **The image of the morphism to the plane is the cubic**: the scheme-theoretic image of
`WeierstrassCurve.planeHomOfEquation` is cut out by the same ideal sheaf as the projective cubic
`E`, because the morphism to `E` is dominant and `E` is reduced. -/
theorem ker_planeHomOfEquation :
    (W.planeHomOfEquation hxy hx).ker = W.toProjective.homogeneousIdeal.projι.ker := by
  have := IsSchemeTheoreticallyDominant.of_isDominant (W.projModelHomOfEquation hxy hx)
  exact Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant _ _

/-- **The factor through the normalization of the image pulls back `k(x, y)`**: if `h : X ⟶ C^ν`
factors `WeierstrassCurve.planeHomOfEquation` through the normalization `ν : C^ν ⟶ C` of its
scheme-theoretic image, then the rational functions pulled back along `h` are those of
`k(x, y)`. So the degree of `h` is `[k(X) : k(x, y)]`. -/
theorem fieldRange_functionFieldMap_of_comp_fromNormalization_eq_toImage
    {h : X ⟶ ((W.planeHomOfEquation hxy hx).image.fromSpecStalk
      (genericPoint (W.planeHomOfEquation hxy hx).image)).normalization} [IsDominant h]
    (hh : h ≫ ((W.planeHomOfEquation hxy hx).image.fromSpecStalk
      (genericPoint (W.planeHomOfEquation hxy hx).image)).fromNormalization =
        (W.planeHomOfEquation hxy hx).toImage) :
    h.functionFieldMap.hom.fieldRange = k⟮x, y⟯.toSubfield := by
  -- the projective plane is of finite type over `k` through its coefficient morphism
  let : (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k)).Over (Spec (.of k)) :=
    ⟨Proj.toSpecCoeff _⟩
  have : LocallyOfFiniteType (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) ↘
      Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (Proj.toSpecCoeff _))
  -- the source of `projι` is `W.projModel` up to unfolding `WeierstrassCurve.Projective.grading`
  have : @IsClosedImmersion W.projModel _ W.toProjective.homogeneousIdeal.projι :=
    inferInstanceAs (IsClosedImmersion W.toProjective.homogeneousIdeal.projι)
  rw [Scheme.Hom.fieldRange_functionFieldMap_of_comp_fromNormalization_eq_toImage k _ hh,
    Scheme.Hom.fieldRange_functionFieldMap_toImage_of_comp_eq (W.projModelHomOfEquation hxy hx)
      W.toProjective.homogeneousIdeal.projι (W.planeHomOfEquation hxy hx) rfl,
    fieldRange_functionFieldMap_projModelHomOfEquation]

end WeierstrassCurve
