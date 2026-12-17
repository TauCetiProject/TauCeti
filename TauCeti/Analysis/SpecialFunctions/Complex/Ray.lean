/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex rays

This file records norms, continuity of restrictions and principal powers on rays `r e^{iy}`.
These facts support rotation of Laplace integrals in logarithmic coordinates.

The ray lemmas are adapted from the ray Laplace development of B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMFMathlib/Analysis/Integral/RayLaplace.lean`.
-/

public section

open Set Real

namespace Complex

/-- The norm of `r e^{iy}` is `r` for `r ≥ 0`. -/
theorem norm_ofReal_mul_exp_mul_I {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    ‖(r : ℂ) * exp (y * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- Restricting a function continuous at every point of a ray to its positive radial
parameter gives a continuous function. -/
theorem continuousOn_ray_of_continuousAt {E : Type*} [TopologicalSpace E]
    {f : ℂ → E} {θ : ℝ}
    (hc : ∀ r : ℝ, 0 < r → ContinuousAt f (r * exp (θ * I))) :
    ContinuousOn (fun r : ℝ => f (r * exp (θ * I))) (Ioi 0) := fun r hr =>
  ((hc r hr).comp (f := fun r : ℝ => (r : ℂ) * exp (θ * I))
    (by fun_prop)).continuousWithinAt

/-- Principal complex powers on the ray of angle `θ ∈ (-π, π]` separate into their radial and
angular factors. -/
theorem ofReal_mul_exp_mul_I_cpow {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Ioc (-π) π) (β : ℂ) :
    ((r : ℂ) * exp (θ * I)) ^ β = (r : ℂ) ^ β * exp (θ * I * β) := by
  rw [ofReal_mul_cpow hr, TauCeti.exp_cpow (by simpa using hθ.1) (by simpa using hθ.2), mul_comm β]

end Complex
