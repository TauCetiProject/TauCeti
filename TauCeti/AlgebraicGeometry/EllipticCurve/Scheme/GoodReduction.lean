/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth

import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic

/-!
# Good reduction and smoothness of the projective integral model

Over a discrete valuation ring `R` with fraction field `K`, an integral Weierstrass equation over
`K` has good reduction exactly when the projective model of its integral model is smooth over
`Spec R`. Both sides force the equation to be minimal.

## Main results

* `WeierstrassCurve.hasGoodReduction_iff_smooth_integralModel_projModelOver`: good reduction of an
  integral equation is equivalent to smoothness of its projective integral model.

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

end WeierstrassCurve
