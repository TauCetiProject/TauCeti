/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradients of functions that are linear far out

If a real function `H` on a real inner product space equals the linear functional
`v ↦ t ⟪a, v⟫_ℝ` wherever `‖v‖ ≥ C`, then at every point `w` with `‖w‖ > C` it agrees with that
functional on a neighbourhood of `w`, so its gradient there is the constant `t a`. This is the shape
of a Hamiltonian that is linear outside a ball, as in Gromov's forced discs.

## Main results

* `TauCeti.eq_smul_of_hasGradientAt_of_lt_norm`: the gradient far out is `t a`.
-/

public section

open scoped InnerProductSpace Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The gradient far out.** If a real function `H` on a real inner product space equals
`t ⟪a, v⟫_ℝ` wherever `‖v‖ ≥ C`, then at every `w` with `‖w‖ > C` its gradient is `t a`. -/
theorem eq_smul_of_hasGradientAt_of_lt_norm {H : F → ℝ} {a g w : F} {t C : ℝ}
    (hH : ∀ v, C ≤ ‖v‖ → H v = t * ⟪a, v⟫_ℝ) (hg : HasGradientAt H g w) (hw : C < ‖w‖) :
    g = t • a := by
  have hlin : HasGradientAt (fun v ↦ t * ⟪a, v⟫_ℝ) (t • a) w := by
    simpa only [real_inner_smul_left] using hasGradientAt_inner_const_left (𝕜 := ℝ) (t • a) w
  have heq : H =ᶠ[𝓝 w] fun v ↦ t * ⟪a, v⟫_ℝ :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
      fun v hv ↦ hH v hv.le
  exact hg.unique (hlin.congr_of_eventuallyEq heq)

end TauCeti
