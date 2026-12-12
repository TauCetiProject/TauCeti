/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivative of a quotient times its denominator

The product rule recovers the derivative of the numerator when the denominator
is nonzero at the point of differentiation.
-/

public section

open scoped Topology

namespace TauCeti

/-- At a nonzero denominator, the product rule for a quotient times its denominator
recovers the derivative of the numerator. -/
theorem deriv_div_mul_add_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (hgx : g x ≠ 0) :
    deriv (fun y ↦ f y / g y) x * g x + (f x / g x) * deriv g x = deriv f x := by
  have heq : (fun y ↦ (f y / g y) * g y) =ᶠ[𝓝 x] f :=
    (hg.continuousAt.eventually_ne hgx).mono fun y hy ↦ div_mul_cancel₀ (f y) hy
  have hprod := ((hf.div hg hgx).hasDerivAt.mul hg.hasDerivAt).congr_of_eventuallyEq heq.symm
  exact hprod.unique hf.hasDerivAt

end TauCeti
