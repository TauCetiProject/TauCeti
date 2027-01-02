/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model

/-!
# Weierstrass coordinates on the projective model

Let `W` be a Weierstrass curve over a field `k`, with projective model `E`. The function field of
`E` is identified with the function field `k(W)` of the affine equation by
`WeierstrassCurve.projModelFunctionFieldBaseAlgEquiv`. This file transports the affine coordinates
`x` and `y` and the place at infinity of `k(W)` along that identification: they are Weierstrass
coordinates on the function field of `E`, at a place of degree one. No nonsingularity of `W` is
needed.

This is what lets the function-field results about Weierstrass coordinates, such as the divisor of
the differential `dx`, be applied to the projective model.

## Main results

All in the namespace `WeierstrassCurve`:

* `isWeierstrassCoordinates_projModel`: the coordinate functions are Weierstrass coordinates on
  the function field of the projective model.
* `degree_map_infinity`: the corresponding place of the function field of the projective model has
  degree one.
-/

public section

open AlgebraicGeometry TauCeti

universe u

namespace WeierstrassCurve

-- The function field of the projective model carries the `k`-algebra structure defined by its
-- structure morphism, which is the one used by the differential sheaf and the genus theory.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {k : Type u} [Field k] (W : WeierstrassCurve k)

/-- **The coordinate functions are Weierstrass coordinates on the projective model**: transported
to the function field of the projective model of `W`, the affine coordinates `x` and `y` are
Weierstrass coordinates for `W` at the place of the point at infinity. -/
theorem isWeierstrassCoordinates_projModel :
    Place.IsWeierstrassCoordinates
      ((Place.infinity W.toAffine).map W.projModelFunctionFieldBaseAlgEquiv.symm)
      W (W.projModelFunctionFieldBaseAlgEquiv.symm W.toAffine.genericX)
      (W.projModelFunctionFieldBaseAlgEquiv.symm W.toAffine.genericY) :=
  (Place.isWeierstrassCoordinates_infinity W).map _

/-- The place of the point at infinity, transported to the function field of the projective model,
has degree one. -/
theorem degree_map_infinity :
    ((Place.infinity W.toAffine).map W.projModelFunctionFieldBaseAlgEquiv.symm).degree = 1 := by
  rw [Place.degree_map, Place.degree_infinity]

end WeierstrassCurve
