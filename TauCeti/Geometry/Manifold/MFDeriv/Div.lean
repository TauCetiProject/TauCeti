/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The quotient rule for scalar functions on a manifold

Mathlib has the quotient rule for functions on a manifold as `HasMFDerivAt.div`. This file states
it for the differential `mvfderiv`, applied to a tangent vector.

## Main results

* `TauCeti.mvfderiv_fun_div_apply`: `d(u / f)(v) = du(v) / f - u df(v) / f²`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The quotient rule** on a manifold: `d(u / f)(v) = du(v) / f - u df(v) / f²` at a point where
`u` and `f` are differentiable and `f` does not vanish. -/
theorem mvfderiv_fun_div_apply {u f : M → 𝕜} {x : M} (hu : MDiffAt u x) (hf : MDiffAt f x)
    (hx : f x ≠ 0) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ u y / f y) x v =
      mvfderiv I u x v / f x - u x * mvfderiv I f x v / f x ^ 2 := by
  have h := congrArg (fun L ↦ L v) (hu.hasMFDerivAt.div hf.hasMFDerivAt hx).mfderiv
  simp only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  refine Eq.trans h ?_
  -- The derivative in `HasMFDerivAt.div` is a combination of maps `E →L[𝕜] 𝕜`, to which the
  -- tangent spaces unfold.
  change 1 / f x * _ - u x / f x ^ 2 * _ = _
  rw [one_div_mul_eq_div, div_mul_eq_mul_div]
  rfl

end TauCeti
