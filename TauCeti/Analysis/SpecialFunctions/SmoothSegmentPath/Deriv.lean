/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.ODE.Regularity

/-!
# The derivative of the interpolating cylinder

The cylinder `TauCeti.loopInterpolation x x'` is `x(t) + ψ(s) (x'(t) - x(t))`, for the profile
`ψ = Real.smoothTransition`. At a point `(s, t)` where the loops `x` and `x'` have velocities `v`
and `v'`, its partial derivative in `s` is `ψ'(s) (x'(t) - x(t))` and its partial derivative in `t`
is `v + ψ(s) (v' - v)`, the interpolation of the two velocities.

## Main results

* `TauCeti.loopInterpolation_eq_lineMap`: the cylinder at `(s, t)` is the point with parameter
  `ψ(s)` of the segment from `x(t)` to `x'(t)`.
* `TauCeti.hasFDerivAt_loopInterpolation`: the derivative of the cylinder.
* `TauCeti.fderiv_loopInterpolation_of_fst_neg`, `TauCeti.fderiv_loopInterpolation_of_one_lt_fst`:
  the derivative at the two ends, where the cylinder is one of the loops.
* `TauCeti.contDiff_loopInterpolation_of_hasDerivAt`,
  `TauCeti.fderiv_loopInterpolation_of_notMem_Icc`: between two solutions of `x' = X(t, x)` with `X`
  of class `C^n`, the cylinder is `C^(n + 1)`, and for `s ∉ [0, 1]` it satisfies `∂_s w = 0` and
  `∂_t w = X(t, w)`.
-/

public section

noncomputable section

open Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interpolating cylinder at `z = (s, t)` is the point with parameter `ψ(s)` of the segment
from `x(t)` to `x'(t)`. -/
theorem loopInterpolation_eq_lineMap (x x' : ℝ → E) (z : ℝ × ℝ) :
    loopInterpolation x x' z = AffineMap.lineMap (x z.2) (x' z.2) (smoothTransition z.1) := by
  obtain ⟨s, t⟩ := z
  rw [loopInterpolation_apply, smoothSegmentPath_def, AffineMap.lineMap_apply_module', add_comm]

/-- **The derivative of the interpolating cylinder.** If the loops `x` and `x'` have velocities `v`
and `v'` at `t`, the cylinder `loopInterpolation x x'` is differentiable at `z = (s, t)`, with
partial derivative `ψ'(s) (x'(t) - x(t))` in `s` and `v + ψ(s) (v' - v)` in `t`. -/
theorem hasFDerivAt_loopInterpolation {x x' : ℝ → E} {v v' : E} {z : ℝ × ℝ}
    (hx : HasDerivAt x v z.2) (hx' : HasDerivAt x' v' z.2) :
    HasFDerivAt (loopInterpolation x x')
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (deriv smoothTransition z.1 • (x' z.2 - x z.2)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v + smoothTransition z.1 • (v' - v))) z := by
  have hp : HasDerivAt smoothTransition (deriv smoothTransition z.1) z.1 :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero z.1).hasDerivAt
  have heq : loopInterpolation x x' = fun w ↦ x w.2 + smoothTransition w.1 • (x' w.2 - x w.2) :=
    funext fun ⟨s, t⟩ ↦ (loopInterpolation_apply x x' s t).trans (smoothSegmentPath_def _ _ s)
  have hc := (hx.hasFDerivAt.comp z hasFDerivAt_snd).add ((hp.hasFDerivAt.comp z
    hasFDerivAt_fst).smul ((hx'.hasFDerivAt.comp z hasFDerivAt_snd).sub
      (hx.hasFDerivAt.comp z hasFDerivAt_snd)))
  rw [heq]
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp
  module

/-- At a point `z = (s, t)` with `s < 0`, the interpolating cylinder is the loop `x`, so its
derivative has the partial derivative `0` in `s` and the velocity `v` of `x` in `t`. -/
theorem fderiv_loopInterpolation_of_fst_neg {x : ℝ → E} (x' : ℝ → E) {v : E} {z : ℝ × ℝ}
    (hx : HasDerivAt x v z.2) (hz : z.1 < 0) :
    fderiv ℝ (loopInterpolation x x') z = (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by
  rw [(eventuallyEq_loopInterpolation_of_fst_neg x x' hz).fderiv_eq]
  refine (hx.hasFDerivAt.comp z hasFDerivAt_snd).fderiv.trans ?_
  ext <;> simp

/-- At a point `z = (s, t)` with `1 < s`, the interpolating cylinder is the loop `x'`, so its
derivative has the partial derivative `0` in `s` and the velocity `v'` of `x'` in `t`. -/
theorem fderiv_loopInterpolation_of_one_lt_fst (x : ℝ → E) {x' : ℝ → E} {v' : E} {z : ℝ × ℝ}
    (hx' : HasDerivAt x' v' z.2) (hz : 1 < z.1) :
    fderiv ℝ (loopInterpolation x x') z = (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v' := by
  rw [(eventuallyEq_loopInterpolation_of_one_lt_fst x x' hz).fderiv_eq]
  refine (hx'.hasFDerivAt.comp z hasFDerivAt_snd).fderiv.trans ?_
  ext <;> simp

/-- The interpolating cylinder between two solutions of `x' = X(t, x)`, with `X` jointly `C^n`, is
`C^(n + 1)`. -/
theorem contDiff_loopInterpolation_of_hasDerivAt {n : ℕ∞} {X : ℝ → E → E} {x x' : ℝ → E}
    (hX : ContDiff ℝ n (Function.uncurry X)) (hx : ∀ t, HasDerivAt x (X t (x t)) t)
    (hx' : ∀ t, HasDerivAt x' (X t (x' t)) t) : ContDiff ℝ (n + 1) (loopInterpolation x x') :=
  mod_cast contDiff_loopInterpolation (n := n + 1) (mod_cast contDiff_succ_of_hasDerivAt hX hx)
    (mod_cast contDiff_succ_of_hasDerivAt hX hx')

/-- At a point `z = (s, t)` with `s ∉ [0, 1]`, the interpolating cylinder `w` between two solutions
of `x' = X(t, x)` has the partial derivatives `∂_s w = 0` and `∂_t w = X(t, w)`. -/
theorem fderiv_loopInterpolation_of_notMem_Icc {X : ℝ → E → E} {x x' : ℝ → E} {z : ℝ × ℝ}
    (hx : HasDerivAt x (X z.2 (x z.2)) z.2) (hx' : HasDerivAt x' (X z.2 (x' z.2)) z.2)
    (hz : z.1 ∉ Set.Icc (0 : ℝ) 1) :
    fderiv ℝ (loopInterpolation x x') z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X z.2 (loopInterpolation x x' z)) := by
  rcases lt_or_ge z.1 0 with h | h
  · rw [fderiv_loopInterpolation_of_fst_neg x' hx h, loopInterpolation_of_nonpos x x' h.le z.2]
  · have h' : 1 < z.1 := not_le.1 fun h₁ ↦ hz ⟨h, h₁⟩
    rw [fderiv_loopInterpolation_of_one_lt_fst x hx' h', loopInterpolation_of_one_le x x' h'.le z.2]

end TauCeti
