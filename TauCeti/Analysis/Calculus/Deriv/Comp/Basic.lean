/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Bounds for the derivative of a composite

By the chain rule, the derivative of `h ∘ q` at `x` is that of `h` at `q x` multiplied by that of
`q` at `x`. So a bound for the derivative of `q` compares the derivative of `h ∘ q` with that of
`h`.

## Main results

* `TauCeti.norm_deriv_comp_le_mul`: if `‖q' x‖ ≤ C`, then `‖(h ∘ q)' x‖ ≤ C ‖h' (q x)‖`.
-/

public section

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
