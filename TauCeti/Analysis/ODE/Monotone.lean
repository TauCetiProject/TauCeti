/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of a function along integral curves

`IsIntegralCurveOn.antitoneOn_comp_of_fderiv_apply_nonpos` shows that a function `V` whose
derivative `fderiv ℝ V x (v t x)` along a possibly time-dependent vector field `v` is nonpositive
along a solution `γ` of `x′ = v t x` on a convex time set does not increase along `γ`. This is
the monotonicity step shared by Lyapunov functions and negative gradient trajectories.
-/

public section

namespace IsIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {V : E → ℝ}
  {γ : ℝ → E} {s : Set ℝ}

/-- A function `V` whose derivative `fderiv ℝ V (γ t) (v t (γ t))` along `v` is nonpositive at
the interior times of a convex set `s` does not increase along a solution `γ` of `x′ = v t x` on
`s`, provided `V` is differentiable at every point `γ t` with `t ∈ s`. -/
theorem antitoneOn_comp_of_fderiv_apply_nonpos (hγ : IsIntegralCurveOn γ v s)
    (hs : Convex ℝ s) (hV : ∀ t ∈ s, DifferentiableAt ℝ V (γ t))
    (hdec : ∀ t ∈ interior s, fderiv ℝ V (γ t) (v t (γ t)) ≤ 0) :
    AntitoneOn (V ∘ γ) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (V ∘ γ) (fderiv ℝ V (γ t) (v t (γ t))) s t := fun t ht ↦
    (hV t ht).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) hdec

end IsIntegralCurveOn
