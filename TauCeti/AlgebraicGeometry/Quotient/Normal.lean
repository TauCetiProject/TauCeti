/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.Invariant.Normal.Basic
import TauCeti.RingTheory.Localization.Reduced

/-!
# Normality of invariant spectra

Let a group `G` act on a reduced Noetherian ring `A` that is integrally closed in its total
ring of fractions. The invariant spectrum `Spec (Aᴳ)` is normal, even if `G` is infinite or
`Spec A` is reducible. This gives normality of coarse quotients described by such invariant
spectra. For infinite groups, the fibres of the projection need not be individual orbits.
-/

public section

namespace TauCeti.AffineInvariantQuotient

open TauCeti.AlgebraicGeometry

/-- The invariant spectrum `Spec (Aᴳ)` of any group acting on a reduced Noetherian ring `A`
that is integrally closed in its total ring of fractions is normal. -/
instance isNormalScheme_quotient (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]
    [IsNoetherianRing A] [IsReduced A] [IsIntegrallyClosed A] :
    IsNormalScheme (quotient A G) := by
  have := IsFractionRing.isArtinianRing_of_isReduced A (FractionRing A)
  exact (isNormalScheme_Spec_iff_forall_localization (.of (_root_.FixedPoints.subring A G))).mpr
    (FixedPoints.forall_isDomain_and_isIntegrallyClosed_subring A G)

end TauCeti.AffineInvariantQuotient
