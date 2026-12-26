/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Postcomposition with an equivalence that is linear over a larger field

Mathlib's `ContinuousLinearEquiv.comp_fderiv` computes the derivative of `A ∘ u` for a continuous
linear equivalence `A` over the field of differentiation, without assuming that `u` is
differentiable. Here `A : F ≃L[𝕜'] F'` is linear over a normed algebra `𝕜'` over the field `𝕜` of
differentiation, for instance a complex-linear isomorphism and real derivatives of maps out of `ℂ`:
the `𝕜`-derivative of `A ∘ u` is `A`, with scalars restricted to `𝕜`, composed with that of `u`
(`ContinuousLinearEquiv.comp_fderiv_restrictScalars`).
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 𝕜' E F F' : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 𝕜' F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜' F'] [NormedSpace 𝕜 F'] [IsScalarTower 𝕜 𝕜' F']

/-- Postcomposition with a `𝕜'`-linear equivalence commutes with the `𝕜`-derivative, for every map
`u`: `D(A ∘ u)(x) = A ∘ Du(x)`. -/
theorem comp_fderiv_restrictScalars (A : F ≃L[𝕜'] F') (u : E → F) (x : E) :
    fderiv 𝕜 (fun w ↦ A (u w)) x = ((A : F →L[𝕜'] F').restrictScalars 𝕜).comp (fderiv 𝕜 u x) := by
  simpa [Function.comp_def] using (A.restrictScalars' 𝕜).comp_fderiv (f := u) (x := x)

end ContinuousLinearEquiv
