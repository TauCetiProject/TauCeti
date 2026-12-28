/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.OpenProjection

/-!
# Openness of a finite group quotient

Openness of the projection can be checked on the invariant affine charts.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.InvariantQuotient

/-- The projection onto a finite group quotient glued from invariant affine opens is open. -/
theorem isOpenMap_projection {X : Scheme} {G : Type*} [Group G] [Finite G] {σ : G →* Aut X}
    (hσ : HasInvariantAffineCover σ) : IsOpenMap (projection σ hσ) :=
  (projection_iff (P := topologically IsOpenMap) hσ).mpr fun U ↦
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    AffineInvariantQuotient.isOpenMap_projection _ _

end TauCeti.InvariantQuotient
