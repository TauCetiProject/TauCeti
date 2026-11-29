/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Star.PartialIsometry

/-!
# Partial isometries in C⋆-rings

Every partial isometry in a C⋆-ring has norm at most `1` (`TauCeti.IsPartialIsometry.norm_le_one`).
For quantitative polar perturbation and compression estimates, see
`TauCeti.Analysis.CStarAlgebra.PartialIsometry.Perturbation`.
-/

public section

namespace TauCeti

/-- Every partial isometry in a C⋆-ring has norm at most `1`. -/
theorem IsPartialIsometry.norm_le_one {E : Type*} [NonUnitalNormedRing E] [StarRing E]
    [CStarRing E] {v : E} (hv : IsPartialIsometry v) : ‖v‖ ≤ 1 := by
  have hle : ‖star v * v‖ ≤ 1 := hv.isStarProjection_star_mul_self.norm_le _
  rw [CStarRing.norm_star_mul_self] at hle
  nlinarith [norm_nonneg v]

end TauCeti
