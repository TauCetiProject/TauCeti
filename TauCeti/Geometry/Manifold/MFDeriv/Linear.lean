/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# Manifold derivatives of iterates of linear maps and of linear diffeomorphisms

On a normed space `E`, viewed as a manifold with the model `𝓘(𝕜, E)`, the derivative of the
`n`-th iterate of a continuous linear map `A` is `A ^ n` at every point
(`ContinuousLinearMap.mfderiv_iterate`, `ContinuousLinearMap.mfderiv_iterate_apply`). The
derivative of the diffeomorphism `L.toContDiffDiffeomorph n` of a continuous linear equivalence `L`
is `L` at every point, and that of its inverse is `L.symm`
(`ContinuousLinearEquiv.mfderiv_toContDiffDiffeomorph`,
`ContinuousLinearEquiv.mfderiv_toContDiffDiffeomorph_symm`).
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace ContinuousLinearMap

/-- The derivative of an iterate of a continuous linear map is the corresponding power. -/
theorem mfderiv_iterate (A : E →L[𝕜] E) (n : ℕ) (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (⇑A)^[n] x = A ^ n := by
  rw [← FunLike.coe_pow_eq_iterate]
  exact (A ^ n).mfderiv_eq

/-- The derivative of an iterate of a continuous linear map, applied to a tangent vector, is the
iterate applied to that vector. -/
theorem mfderiv_iterate_apply (A : E →L[𝕜] E) (n : ℕ) (x : E) (v : TangentSpace 𝓘(𝕜, E) x) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (⇑A)^[n] x v = (⇑A)^[n] v := by
  rw [mfderiv_iterate]
  exact congrFun (FunLike.coe_pow_eq_iterate A n) v

end ContinuousLinearMap

namespace ContinuousLinearEquiv

/-- The derivative of the diffeomorphism of a continuous linear equivalence `L` is `L`. -/
theorem mfderiv_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (L.toContDiffDiffeomorph n) x = (L : E →L[𝕜] F) := by
  rw [coe_toContDiffDiffeomorph]
  exact L.mfderiv_eq

/-- The derivative of the inverse of the diffeomorphism of a continuous linear equivalence `L` is
`L.symm`. -/
theorem mfderiv_toContDiffDiffeomorph_symm (L : E ≃L[𝕜] F) (n : ℕ∞ω) (y : F) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) (L.toContDiffDiffeomorph n).symm y = (L.symm : F →L[𝕜] E) := by
  rw [coe_toContDiffDiffeomorph_symm]
  exact L.symm.mfderiv_eq

end ContinuousLinearEquiv
