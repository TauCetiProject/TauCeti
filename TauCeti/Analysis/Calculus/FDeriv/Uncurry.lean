/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Joint differentiability from a scalar partial derivative

Let `U : 𝕜 → E → G` be a map of a scalar variable `τ` (for instance time) and a state `x`. If
`U` has a derivative `g τ x` in `τ` and a Fréchet derivative `DU τ x` in `x`, and both are jointly
continuous, then `↿U` is strictly differentiable at every point, with derivative
`(toSpanSingleton 𝕜 (g τ x)).coprod (DU τ x)`. This is Mathlib's
`hasStrictFDerivAt_uncurry_coprod` with the scalar partial derivative given as a vector, whose
continuity as a map into `𝕜 →L[𝕜] G` is discharged here.

## Main results

* `TauCeti.hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt`: the strict derivative of `↿U`.
* `TauCeti.continuous_uncurry_of_hasDerivAt_of_hasFDerivAt`: `↿U` is jointly continuous.
-/

public section

namespace TauCeti

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {U g : 𝕜 → E → G} {DU : 𝕜 → E → E →L[𝕜] G}

/-- A map `U τ x` with jointly continuous derivative `g τ x` in the scalar variable `τ` and
jointly continuous Fréchet derivative `DU τ x` in `x` is strictly differentiable as a function of
`(τ, x)`, with derivative `(toSpanSingleton 𝕜 (g τ x)).coprod (DU τ x)`. -/
theorem hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt (hg : Continuous ↿g)
    (hDU : Continuous ↿DU) (hUt : ∀ τ x, HasDerivAt (U · x) (g τ x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) (p : 𝕜 × E) :
    HasStrictFDerivAt ↿U
      ((ContinuousLinearMap.toSpanSingleton 𝕜 (g p.1 p.2)).coprod (DU p.1 p.2)) p := by
  have hc : Continuous fun q : 𝕜 × E ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (g q.1 q.2) :=
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 G).continuous.comp hg
  exact hasStrictFDerivAt_uncurry_coprod (u := p)
    (f₁ := fun τ x ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (g τ x))
    (.of_forall fun q ↦ (hUt q.1 q.2).hasFDerivAt) (.of_forall fun q ↦ hUx q.1 q.2)
    hc.continuousAt hDU.continuousAt

/-- A map `U τ x` with jointly continuous derivative in the scalar variable `τ` and jointly
continuous Fréchet derivative in `x` is jointly continuous in `(τ, x)`. -/
theorem continuous_uncurry_of_hasDerivAt_of_hasFDerivAt (hg : Continuous ↿g)
    (hDU : Continuous ↿DU) (hUt : ∀ τ x, HasDerivAt (U · x) (g τ x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) : Continuous ↿U :=
  continuous_iff_continuousAt.2 fun p ↦
    (hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt hg hDU hUt hUx p).continuousAt

end TauCeti
