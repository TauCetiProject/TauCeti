/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.TropicalVertex.Basic

/-!
# The tropical vertex group

The tropical vertex group is assembled from the finite BCH groups of the degree truncations
of the logarithmic Lie algebra. Its elements are compatible families of finite-order labels.
-/

public noncomputable section

namespace TauCeti

open scoped TropicalVertex

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable [DecidableEq Γ] [Algebra ℚ R]

/-- The tropical vertex group is the completed BCH group of the logarithmic Lie algebra. -/
abbrev tropicalVertexGroup (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) :=
  d.completedBCHGroup (R := ℚ)
    (fun n : Γ => (TropicalVertex.grading (R := R) d ρ n).restrictScalars ℚ)

end TauCeti
