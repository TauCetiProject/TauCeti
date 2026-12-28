/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
-- Proof-only: the endomorphism ring homomorphism packages the differential scalar.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential

/-!
# The differential scalar of an endomorphism

The differential scalar of a morphism was introduced in `Isogeny/InvariantDifferential.lean` as the
constant by which it acts on the invariant differential. The endomorphism ring homomorphism is
`WeierstrassCurve.endDifferentialRingHom`, with integrality of its values in
`WeierstrassCurve.isIntegral_endDifferentialRingHom` (`Isogeny/FormalSeries/Integrality.lean`).
This file records the value of the differential scalar on integer-cast endomorphisms.

Over a characteristic-zero field, an endomorphism is multiplication by an integer exactly when its
differential scalar is that integer
(`WeierstrassCurve.Affine.differentialScalar_eq_intCast_iff`).

## Main results

* `WeierstrassCurve.Affine.differentialScalar_intCast`: multiplication by `n` has differential
  scalar `n`.
* `WeierstrassCurve.Affine.differentialScalar_natCast`: multiplication by a natural number `n`
  has differential scalar `n`.
* `WeierstrassCurve.Affine.differentialScalar_eq_intCast_iff`: over a characteristic-zero field,
  the differential scalar of an endomorphism is `n` exactly when the endomorphism is `n`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5 and III.6.2.
-/

public section

open WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open TauCeti.Isogeny

variable {F : Type*} [Field F]

/-- The differential scalar of multiplication by an integer is that integer. -/
@[simp]
theorem differentialScalar_intCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℤ) :
    ((n : TauCeti.Isogeny.Hom W W)).differentialScalar = (n : F) := by
  rw [← WeierstrassCurve.endDifferentialRingHom_apply]
  exact map_intCast (WeierstrassCurve.endDifferentialRingHom W) n

/-- The differential scalar of multiplication by a natural number is that natural number. -/
@[simp]
theorem differentialScalar_natCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℕ) :
    (((n : ℕ) : TauCeti.Isogeny.Hom W W)).differentialScalar = (n : F) := by
  simpa using W.differentialScalar_intCast (n : ℤ)

/-- Over a characteristic-zero field, an endomorphism has differential scalar `n` if and only if
it is multiplication by `n`. -/
theorem differentialScalar_eq_intCast_iff [CharZero F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (f : TauCeti.Isogeny.Hom W W) (n : ℤ) :
    f.differentialScalar = (n : F) ↔ f = (n : TauCeti.Isogeny.Hom W W) := by
  rw [← WeierstrassCurve.endDifferentialRingHom_apply]
  exact (WeierstrassCurve.endDifferentialRingHom_injective W).eq_iff'
    (map_intCast (WeierstrassCurve.endDifferentialRingHom W) n)

end WeierstrassCurve.Affine

end
