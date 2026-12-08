/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianScheme
public import TauCeti.AlgebraicGeometry.Neron.GoodModel

import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic

/-!
# Good reduction and smoothness of the projective integral model

Over a discrete valuation ring `R` with fraction field `K`, an integral Weierstrass equation over
`K` has good reduction exactly when the projective model of its integral model is smooth over
`Spec R`. Both sides force the equation to be minimal.

An equation with good reduction also gives good reduction of the elliptic curve in the sense of
abelian schemes (`TauCeti.AlgebraicGeometry.AbelianVariety.HasGoodModel`): the projective model of
its integral model is an abelian scheme over `Spec R` whose generic fibre is the projective model
of the equation over `K`. More generally this holds over any ring `R` for an elliptic Weierstrass
curve over `R` and its extension of coefficients to an `R`-algebra `K` that is a field.

## Main results

* `WeierstrassCurve.hasGoodReduction_iff_smooth_integralModel_projModelOver`: good reduction of an
  integral equation is equivalent to smoothness of its projective integral model.
* `WeierstrassCurve.hasGoodModel_toAbelianVariety_map`: for an elliptic Weierstrass curve `W` over a
  ring `R` and a field `K` with `Algebra R K`, the elliptic curve `W.map (algebraMap R K)` has good
  reduction over `R` in the sense of abelian schemes.
* `WeierstrassCurve.hasGoodModel_toAbelianVariety`: over a discrete valuation ring, an equation
  with good reduction defines an elliptic curve with good reduction in the sense of abelian schemes.
* `WeierstrassCurve.variableChange_hasGoodModel_toAbelianVariety_iff`: good reduction in the sense
  of abelian schemes does not depend on the chosen Weierstrass equation.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.5.
* S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, §1.5.
-/

public section

open AlgebraicGeometry

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Good reduction is smoothness of the projective integral model.** Over a discrete valuation
ring `R` with fraction field `K`, an integral Weierstrass equation over `K` has good reduction
exactly when the projective model of its integral model is smooth over `Spec R`. Both sides force
the equation to be minimal. -/
theorem hasGoodReduction_iff_smooth_integralModel_projModelOver
    (W : WeierstrassCurve K) [IsIntegral R W] :
    W.HasGoodReduction R ↔ Smooth (W.integralModel R).projModelOver := by
  rw [smooth_projModelOver_iff, isElliptic_iff, hasGoodReduction_iff_isUnit_integralModel_Δ]

section AbelianScheme

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

/-- **An elliptic curve over a ring extends its generic fibre.** Let `W` be an elliptic Weierstrass
curve over a commutative ring `R` and `K` a field with `Algebra R K`. The elliptic curve
`W.map (algebraMap R K)` over `K` has good reduction over `R`: the abelian scheme
`W.toAbelianScheme` over `Spec R` has generic fibre the projective model of
`W.map (algebraMap R K)`, through the base change isomorphism `toAbelianSchemeBaseChangeIso`, which
respects the group laws. -/
theorem hasGoodModel_toAbelianVariety_map {R : Type u} [CommRing R] {K : Type u} [Field K]
    [Algebra R K] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.map (algebraMap R K)).toAbelianVariety.HasGoodModel R :=
  (AbelianVariety.hasGoodModel_def R _).2 ⟨W.toAbelianScheme, ⟨(AbelianScheme.toOverFunctor.mapIso
    (W.toAbelianSchemeBaseChangeIso (algebraMap R K))).symm ≪≫
      eqToIso (toAbelianVariety_toOver _).symm⟩⟩

/-- **Good reduction of an equation is good reduction of the elliptic curve.** Over a discrete
valuation ring `R` with fraction field `K`, if a Weierstrass equation `W` over `K` has good
reduction, then the elliptic curve of `W` has good reduction over `R` in the sense of abelian
schemes: the projective model of the integral model of `W` is an abelian scheme over `Spec R` with
generic fibre the projective model of `W`. -/
theorem hasGoodModel_toAbelianVariety (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.HasGoodReduction R] :
    W.toAbelianVariety.HasGoodModel R := by
  have : (W.integralModel R).IsElliptic := (isElliptic_iff _).2 <|
    (hasGoodReduction_iff_isUnit_integralModel_Δ R W).1 inferInstance
  refine (hasGoodModel_toAbelianVariety_map (K := K) (W.integralModel R)).of_iso (eqToIso ?_)
  rw [toAbelianVariety_toOver, toAbelianVariety_toOver]
  exact congrArg (fun W ↦ Over.mk W.projModelOver) (baseChange_integralModel_eq R W)

/-- **Good reduction in the sense of abelian schemes does not depend on the equation.** For an
admissible change of variables `C` over `K`, the elliptic curves of `C • W` and of `W` have good
reduction over `R` simultaneously: the change of variables identifies their projective models
over `Spec K` (`projModelVariableChangeIso`). -/
theorem variableChange_hasGoodModel_toAbelianVariety_iff {R : Type u} [CommRing R] {K : Type u}
    [Field K] [Algebra R K] (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).toAbelianVariety.HasGoodModel R ↔ W.toAbelianVariety.HasGoodModel R := by
  let e : (C • W).toAbelianVariety.toOver ≅ W.toAbelianVariety.toOver :=
    eqToIso (toAbelianVariety_toOver _) ≪≫
      Over.isoMk (g := Over.mk W.projModelOver) (W.projModelVariableChangeIso C)
        (W.projModelVariableChangeIso_hom_projModelOver C) ≪≫
      eqToIso (toAbelianVariety_toOver _).symm
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end AbelianScheme

end WeierstrassCurve
