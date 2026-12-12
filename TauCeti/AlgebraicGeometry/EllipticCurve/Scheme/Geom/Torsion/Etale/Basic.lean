/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale

/-!
# The `n`-torsion of an elliptic curve over a field is étale when `n` is invertible

Let `E` be an elliptic curve over a field `K` and let `n` be an integer which is invertible in `K`.
This file proves that the `n`-torsion `E[n]` (`EllipticCurveGeom.torsion`) is étale over
`Spec K`, part of Katz–Mazur 2.3.1.

The isomorphism between `K` and the global sections of `Spec K` transports invertibility to
the base of the smooth commutative group scheme, where the relative torsion theorem applies.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_torsion_hom`: over a field in which `n` is
  invertible, the `n`-torsion `E[n]` is étale.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.3.1.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K)))

/-- **The `n`-torsion of an elliptic curve over a field is étale** when `n` is invertible
(Katz–Mazur 2.3.1). For an elliptic curve `E` over a field `K` and an integer `n` with
`(n : K) ≠ 0`, the `n`-torsion `E[n]` is étale over `Spec K`. -/
theorem etale_torsion_hom {n : ℤ} (hn : (n : K) ≠ 0) : Etale (E.torsion n).X.hom := by
  have : Smooth E.toCommGrp.X.hom := SmoothOfRelativeDimension.smooth 1 E.structureMap
  rw [E.torsion_eq_kernel, ← GroupScheme.torsion_eq_kernel]
  apply GroupScheme.etale_torsion_hom_of_isUnit E.toCommGrp
  simpa only [map_intCast] using
    (isUnit_iff_ne_zero.mpr hn).map (Scheme.ΓSpecIso (.of K)).inv.hom

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
