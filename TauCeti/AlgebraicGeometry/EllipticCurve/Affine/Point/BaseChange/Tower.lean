/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Points of a Weierstrass curve in a tower of base changes

Let `W` be a Weierstrass curve over `R` and `S` an `R`-algebra. For a field `F` over `S`, the curves
`(W⁄S)⁄F` and `W⁄F` are equal (`WeierstrassCurve.baseChange_baseChange`), so their points
correspond. This file shows that the correspondence commutes with the maps on points along
homomorphisms of fields over `S`.

## Main results

* `WeierstrassCurve.Affine.Point.cast_baseChange_baseChange_map`: the naturality in `F`.
-/

public section

namespace WeierstrassCurve.Affine.Point

/-- **The identification of the points of `(W⁄S)⁄F` and `W⁄F` is natural in the field `F`.** On
`W⁄F`, a homomorphism of fields over `S` acts through its restriction of scalars to `R`. -/
theorem cast_baseChange_baseChange_map {R S F K : Type*} [CommRing R] [CommRing S] [Field F]
    [Field K] [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F] [Algebra R K]
    [Algebra S K] [IsScalarTower R S K] [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve R)
    (σ : F →ₐ[S] K) (P : ((W⁄S)⁄F).toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
        (W.baseChange_baseChange (A := S) K) (map σ P) =
      map (σ.restrictScalars R) (AddEquiv.cast
        (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
        (W.baseChange_baseChange (A := S) F) P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← zero_def, _root_.map_zero]
  · rw [map_some, AddEquiv.cast_apply, cast_some (W.baseChange_baseChange (A := S) K),
      AddEquiv.cast_apply, cast_some (W.baseChange_baseChange (A := S) F), map_some]
    simp only [AlgHom.restrictScalars_apply]

end WeierstrassCurve.Affine.Point
