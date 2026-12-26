/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar.Basic

/-!
# Reflections as isometries of a symmetric bilinear form

For a symmetric bilinear form `B`, the reflection `TauCeti.QuadraticMap.reflection` of the quadratic
form `x ↦ B x x` in a vector `v` with `B v v` invertible is an isometry of `B`, when `2` is a
regular scalar (`TauCeti.QuadraticMap.reflection_mem_isometryGroup`).
-/

public section

namespace TauCeti.QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Reflections are isometries of the bilinear form.** For a symmetric bilinear form `B`, the
reflection of `x ↦ B x x` in a vector `v` with `B v v` invertible preserves `B`, as soon as `2` is a
regular scalar. -/
theorem reflection_mem_isometryGroup (h2 : IsSMulRegular R (2 : R))
    {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (v : M) [Invertible (B.toQuadraticMap v)] :
    reflection B.toQuadraticMap v ∈ B.isometryGroup := by
  rw [← orthogonalGroup_toQuadraticMap_eq_isometryGroup h2 hB]
  exact reflection_mem_orthogonalGroup _ v

end TauCeti.QuadraticMap
