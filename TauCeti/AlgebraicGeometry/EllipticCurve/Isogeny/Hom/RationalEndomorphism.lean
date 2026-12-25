/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Integrality
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Rational endomorphisms of elliptic curves

The differential scalar embeds the endomorphism ring of an elliptic curve over `ℚ` into `ℚ`,
and each scalar in its image is integral over the integers. Thus every endomorphism defined
over `ℚ` is multiplication by a unique integer, including for curves with geometric complex
multiplication (`WeierstrassCurve.rat_intCastRingHom_bijective`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.5 and III.6.
-/

public section

open TauCeti.Isogeny

namespace WeierstrassCurve

/-- Every endomorphism defined over `ℚ` of an elliptic curve over `ℚ` is multiplication by a
unique integer. This includes curves with geometric complex multiplication. -/
theorem rat_intCastRingHom_bijective (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Function.Bijective (Int.castRingHom (Hom E.toAffine E.toAffine)) := by
  refine ⟨Int.cast_injective, fun f ↦ ?_⟩
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_endDifferentialRingHom E f)
  refine ⟨n, endDifferentialRingHom_injective E ?_⟩
  simpa only [Int.coe_castRingHom, map_intCast, algebraMap_int_eq] using hn

end WeierstrassCurve
