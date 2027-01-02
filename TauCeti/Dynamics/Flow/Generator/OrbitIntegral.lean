/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Flow.Generator
import TauCeti.Dynamics.Flow.Orbit.Integral

/-!
# Orbit integrals of directional derivatives along a flow

For a `C¹` real flow `ϕ` on a `C¹` manifold `M` and a `C¹` Banach-space-valued function `ψ : M → F`,
the derivative `L_ϕ ψ : x ↦ mvfderiv I ψ x (ϕ.generator I x)` along the generator is continuous and
satisfies `ψ (ϕ t x) - ψ x = ∫ s in 0..t, L_ϕ ψ (ϕ s x)`.

## Main results

* `Flow.sub_eq_intervalIntegral_mvfderiv_generator`: orbit integrals of `L_ϕ ψ` are the increments
  of `ψ` along orbits.
-/

public section

open Function MeasureTheory
open scoped ContDiff Manifold

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- For a `C¹` flow `ϕ` and a `C¹` Banach-space-valued function `ψ : M → F`, the orbit integral
of the directional derivative `x ↦ mvfderiv I ψ x (ϕ.generator I x)` over `[0, t]` equals
`ψ (ϕ t x) - ψ x`. -/
theorem sub_eq_intervalIntegral_mvfderiv_generator {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ϕ : Flow ℝ M) {ψ : M → F}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ, F) 1 ψ) (t : ℝ) (x : M) :
    ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, mvfderiv I ψ (ϕ s x) (ϕ.generator I (ϕ s x)) :=
  ϕ.sub_eq_intervalIntegral_of_hasDerivAt (continuous_mvfderiv_generator hϕ hψ)
    (fun y ↦ hasDerivAt_comp_orbit (hψ.mdifferentiable one_ne_zero y)
      (mdifferentiable_orbit (hϕ.mdifferentiable one_ne_zero) y 0)) t x

end Flow
