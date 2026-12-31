/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The derivative of a composite

`HasFDerivAt.comp_hasDerivAt_of_tvs` is the chain rule for `l ∘ f`, where `f` is a curve in a
topological vector space and `l` maps into another one, without norms on either space.

By the chain rule, the derivative of `h ∘ q` at `x` is that of `h` at `q x` multiplied by that of
`q` at `x`. So a bound for the derivative of `q` compares the derivative of `h ∘ q` with that of
`h`.

## Main results

* `HasFDerivAt.comp_hasDerivAt_of_tvs`: the chain rule for a map between topological vector spaces
  composed with a curve.
* `TauCeti.norm_deriv_comp_le_mul`: if `‖q' x‖ ≤ C`, then `‖(h ∘ q)' x‖ ≤ C ‖h' (q x)‖`.
-/

public section

/-- The chain rule for a curve `f` in a topological vector space composed with a map `l` into a
topological vector space: the derivative of `l ∘ f` is the Fréchet derivative of `l` applied to the
derivative of `f`. This is `HasFDerivAt.comp_hasDerivAt` without norms on the two spaces. -/
theorem HasFDerivAt.comp_hasDerivAt_of_tvs {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    {l : E → F} {l' : E →L[𝕜] F} {f : 𝕜 → E} {f' : E} (x : 𝕜)
    (hl : HasFDerivAt l l' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ l (f y)) (l' f') x := by
  simpa [Function.comp_def] using (hl.comp x hf.hasFDerivAt).hasDerivAt

namespace TauCeti

/-- If the derivative of `q` at `x` has norm at most `C`, then the derivative of `h ∘ q` at `x` has
norm at most `C` times that of the derivative of `h` at `q x`. -/
theorem norm_deriv_comp_le_mul {𝕜 𝕜' F : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {h : 𝕜' → F} {q : 𝕜 → 𝕜'} {x : 𝕜} {C : ℝ}
    (hh : DifferentiableAt 𝕜' h (q x)) (hq : DifferentiableAt 𝕜 q x) (hqC : ‖deriv q x‖ ≤ C) :
    ‖deriv (fun y ↦ h (q y)) x‖ ≤ C * ‖deriv h (q x)‖ := by
  rw [← Function.comp_def h q, deriv.scomp x hh hq, norm_smul]
  gcongr

end TauCeti
