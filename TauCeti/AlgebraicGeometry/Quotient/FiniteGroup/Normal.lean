/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Affine
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.Invariant.Normal
import TauCeti.RingTheory.Localization.Reduced

/-!
# Normality of affine finite-group quotients
-/

public section

namespace TauCeti.AffineInvariantQuotient

open TauCeti.AlgebraicGeometry

/-- A finite-group quotient of the spectrum of a reduced integrally closed Noetherian
ring is normal, even when the ring has several components. -/
instance isNormalScheme_quotient (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]
    [Finite G] [IsNoetherianRing A] [IsReduced A] [IsIntegrallyClosed A] :
    IsNormalScheme (quotient A G) := by
  have := IsFractionRing.isArtinianRing_of_isReduced A (FractionRing A)
  exact (isNormalScheme_Spec_iff_forall_localization (.of (_root_.FixedPoints.subring A G))).mpr
    (FixedPoints.forall_isDomain_and_isIntegrallyClosed_subring A G)

end TauCeti.AffineInvariantQuotient
