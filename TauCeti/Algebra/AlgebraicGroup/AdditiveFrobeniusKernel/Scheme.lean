/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.PowerBasis

/-!
# The scheme underlying `αₚ`

Over a commutative ring `R` of prime characteristic `p`, the group scheme `αₚ` is the closed
subgroup scheme of the additive group cut out by the Hopf ideal `TauCeti.AlphaP.hopfIdeal`. Its
underlying scheme is the spectrum of `R[x] / (xᵖ)`. It is not reduced, and it has at most one point
if `R` is an Artinian local ring, for instance a field.

## Main results

* `TauCeti.AlphaP.not_isReduced_quotientSpec`: the scheme `αₚ` is not reduced.
* `TauCeti.AlphaP.subsingleton_quotientSpec`: over an Artinian local ring, `αₚ` has at most one
  point.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.AlphaP

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The group scheme `αₚ`, as a closed subgroup of the additive group. -/
local notation "αₚ" =>
  Grp.X (quotientSpec (CommHopfAlgCat.of R (SymmetricAlgebra R R)) (hopfIdeal (R := R) p))

/-- The group scheme `αₚ` is not reduced. -/
theorem not_isReduced_quotientSpec : ¬ IsReduced (αₚ).left := by
  rw [hopfSpec_obj_X_left, affine_isReduced_iff]
  exact coordinateRing_not_isReduced p

/-- Over an Artinian local ring, for instance a field, the group scheme `αₚ` has at most one
point. -/
instance subsingleton_quotientSpec [IsLocalRing R] [IsArtinianRing R] :
    Subsingleton (αₚ).left := by
  have : IsArtinianRing (CoordinateRing (R := R) p) := IsArtinianRing.of_finite R _
  rw [hopfSpec_obj_X_left]
  -- The points of `Spec A` are by definition the prime ideals of `A`, and the quotient Hopf algebra
  -- is by definition `CoordinateRing p`.
  exact inferInstanceAs (Subsingleton (PrimeSpectrum (CoordinateRing (R := R) p)))

end TauCeti.AlphaP
