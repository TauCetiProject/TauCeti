/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.NonlinearEquations.AffineCovariant
import TauCeti.Analysis.Calculus.MeanValue.Quadratic

/-!
# Predictors for continuation methods

In a continuation method a solution curve `s ↦ x(s)` of a parameter-dependent equation
`f(x, s) = 0` is followed from `s = 0` by predicting a starting point `x̂(s)` and correcting it
with Newton's method for `f(·, s)`. A predictor `x̂` has *order* `p` with constant `η` on
`[-ε, ε]` if `‖x(s) - x̂(s)‖ ≤ η |s| ^ p` for `|s| ≤ ε`.

The classical predictor `x̂(s) = x(0)` has order `1` with constant a bound of `‖x'‖` on
`[-ε, ε]`, and the tangent predictor `x̂(s) = x(0) + s x'(0)` has order `2` with constant `C / 2`
for a bound `C` of `‖x''‖` on `[-ε, ε]`. Derivatives are taken within `[-ε, ε]`, and neither
`x'` nor `x''` needs to be continuous: both bounds come from mean value inequalities.

If `f(·, s)` satisfies the hypotheses of the affine-covariant local Newton theorem on a set `D`
with constant `ω`, then Newton's method from the predicted point `x̂(s) ∈ D` converges to `x(s)`
as soon as `η |s| ^ p < 2 / ω` and `B(x(s), η |s| ^ p) ⊆ D`.

## Main definitions

* `TauCeti.IsPredictorOfOrder x xHat p η ε`: `‖x s - xHat s‖ ≤ η |s| ^ p` for `|s| ≤ ε`.

## Main results

* `TauCeti.isPredictorOfOrder_iff`, `TauCeti.IsPredictorOfOrder.norm_sub_le`,
  `TauCeti.IsPredictorOfOrder.mono`: the definition, its use at one parameter value, and
  monotonicity in the constant and the interval.
* `TauCeti.isPredictorOfOrder_const`: the classical predictor has order `1`.
* `TauCeti.isPredictorOfOrder_tangent`: the tangent predictor has order `2`.
* `TauCeti.tendsto_newtonSeq_predictor`: Newton's method from the predicted point converges to
  the point of the curve.

## References

* P. Deuflhard, A. Hohmann, *Numerical Analysis in Modern Scientific Computing: An Introduction*,
  2nd ed., Texts in Applied Mathematics 43, Springer, 2003, §4.4.2: Definition 4.21 and
  Lemma 4.22, p. 104, Lemma 4.23 and Theorem 4.24, p. 105.

The bound for the tangent predictor is adapted, with weaker hypotheses, from
`norm_sub_tangentPredictor_le` in `NASC/NonlinearEquations/GaussNewtonAndContinuation.lean` of
B. Braams, `lean-NASC`, <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

section Defs

variable {E : Type*} [SeminormedAddCommGroup E] {x xHat : ℝ → E} {p : ℕ} {η η' ε ε' s : ℝ}

/-- A predictor `x̂` of order `p` with constant `η` for the path `x` on `[-ε, ε]`:
`‖x(s) - x̂(s)‖ ≤ η |s| ^ p` whenever `|s| ≤ ε`. For `ε < 0` the condition is empty. -/
def IsPredictorOfOrder (x xHat : ℝ → E) (p : ℕ) (η ε : ℝ) : Prop :=
  ∀ s, |s| ≤ ε → ‖x s - xHat s‖ ≤ η * |s| ^ p

/-- The defining condition of a predictor of order `p` with constant `η` on `[-ε, ε]`. -/
theorem isPredictorOfOrder_iff :
    IsPredictorOfOrder x xHat p η ε ↔ ∀ s, |s| ≤ ε → ‖x s - xHat s‖ ≤ η * |s| ^ p :=
  Iff.rfl

/-- The error bound of a predictor of order `p` at a parameter value `s` with `|s| ≤ ε`. -/
theorem IsPredictorOfOrder.norm_sub_le (h : IsPredictorOfOrder x xHat p η ε) (hs : |s| ≤ ε) :
    ‖x s - xHat s‖ ≤ η * |s| ^ p :=
  isPredictorOfOrder_iff.1 h s hs

/-- A predictor of order `p` with constant `η` on `[-ε, ε]` is one with every larger constant on
every smaller interval. -/
theorem IsPredictorOfOrder.mono (h : IsPredictorOfOrder x xHat p η ε) (hη : η ≤ η')
    (hε : ε' ≤ ε) : IsPredictorOfOrder x xHat p η' ε' :=
  isPredictorOfOrder_iff.2 fun s hs ↦ (h.norm_sub_le (hs.trans hε)).trans
    (mul_le_mul_of_nonneg_right hη (pow_nonneg (abs_nonneg s) p))

end Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The classical predictor.** If the path `x` has derivative `x' t` within `[-ε, ε]` at every
point `t` of that interval, with `‖x' t‖ ≤ η`, then the constant predictor `x̂(s) = x(0)` has
order `1` with constant `η` on `[-ε, ε]`. -/
theorem isPredictorOfOrder_const {x x' : ℝ → E} {η ε : ℝ}
    (hx : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt x (x' t) (Icc (-ε) ε) t)
    (hη : ∀ t ∈ Icc (-ε) ε, ‖x' t‖ ≤ η) :
    IsPredictorOfOrder x (fun _ ↦ x 0) 1 η ε := by
  refine isPredictorOfOrder_iff.2 fun s hs ↦ ?_
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := abs_le.1 (abs_zero.trans_le ((abs_nonneg s).trans hs))
  have hcv : Convex ℝ (Icc (-ε) ε) := convex_Icc (-ε) ε
  have h := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le hx hη h0 (abs_le.1 hs)
  rwa [sub_zero, Real.norm_eq_abs, ← pow_one |s|] at h

/-- **The tangent predictor.** If the path `x` has derivative `x' t`, and `x'` has derivative
`x'' t`, within `[-ε, ε]` at every point `t` of that interval, with `‖x'' t‖ ≤ C`, then the
tangent predictor `x̂(s) = x(0) + s x'(0)` has order `2` with constant `C / 2` on `[-ε, ε]`. -/
theorem isPredictorOfOrder_tangent {x x' x'' : ℝ → E} {C ε : ℝ}
    (hx : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt x (x' t) (Icc (-ε) ε) t)
    (hx' : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt x' (x'' t) (Icc (-ε) ε) t)
    (hC : ∀ t ∈ Icc (-ε) ε, ‖x'' t‖ ≤ C) :
    IsPredictorOfOrder x (fun s ↦ x 0 + s • x' 0) 2 (C / 2) ε := by
  refine isPredictorOfOrder_iff.2 fun s hs ↦ ?_
  have hcv : Convex ℝ (Icc (-ε) ε) := convex_Icc (-ε) ε
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := abs_le.1 (abs_zero.trans_le ((abs_nonneg s).trans hs))
  -- The derivative of `x` moves away from `x' 0` at most linearly.
  have hbound (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      ‖ContinuousLinearMap.toSpanSingleton ℝ (x' t) -
        ContinuousLinearMap.toSpanSingleton ℝ (x' 0)‖ ≤ C * ‖t - 0‖ := by
    rw [← ContinuousLinearMap.toSpanSingleton_sub, ContinuousLinearMap.norm_toSpanSingleton]
    exact hcv.norm_image_sub_le_of_norm_hasDerivWithin_le hx' hC h0 ht
  have h := hcv.norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (fun t ht ↦ (hx t ht).hasFDerivWithinAt) hbound h0 (abs_le.1 hs)
  calc ‖x s - (x 0 + s • x' 0)‖
    _ = ‖x s - x 0 - ContinuousLinearMap.toSpanSingleton ℝ (x' 0) (s - 0)‖ := by
      rw [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, sub_sub]
    _ ≤ C / 2 * (‖(0 : ℝ) - 0‖ + ‖s - 0‖) * ‖s - 0‖ := h
    _ = C / 2 * |s| ^ 2 := by
      rw [sub_zero, sub_zero, norm_zero, zero_add, Real.norm_eq_abs, mul_assoc, ← sq]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Newton's method from the predicted point.** Fix a parameter value `s` with `|s| ≤ ε`. Let
`f(·, s)` have invertible derivative `f' s y` at every `y ∈ D`, with
`‖f'(s, y)⁻¹ (f'(s, z) - f'(s, y)) (z - y)‖ ≤ ω ‖z - y‖²` for `y, z ∈ D`, let `x s` be a zero of
`f(·, s)`, and let `x̂` be a predictor of order `p` with constant `η` for `x` on `[-ε, ε]`. If
`η |s| ^ p < 2 / ω`, `x̂(s) ∈ D` and `B(x(s), η |s| ^ p) ⊆ D`, the Newton iterates for `f(·, s)`
from `x̂(s)` converge to `x(s)`. -/
theorem tendsto_newtonSeq_predictor {f : ℝ → E → F} {f' : ℝ → E → E →L[ℝ] F} {D : Set E}
    {x xHat : ℝ → E} {p : ℕ} {η ε ω s : ℝ}
    (hf : ∀ y ∈ D, HasFDerivAt (f s) (f' s y) y) (hinv : ∀ y ∈ D, (f' s y).IsInvertible)
    (hcov : ∀ y ∈ D, ∀ z ∈ D,
      ‖(f' s y).inverse ((f' s z - f' s y) (z - y))‖ ≤ ω * ‖z - y‖ ^ 2)
    (hzero : f s (x s) = 0) (hpred : IsPredictorOfOrder x xHat p η ε)
    (hs : |s| ≤ ε) (hstep : η * |s| ^ p < 2 / ω) (hHat : xHat s ∈ D)
    (hball : ball (x s) (η * |s| ^ p) ⊆ D) :
    Tendsto (newtonSeq (f s) (xHat s)) atTop (𝓝 (x s)) := by
  have h₁ : ‖xHat s - x s‖ ≤ η * |s| ^ p := (norm_sub_rev _ _).trans_le (hpred.norm_sub_le hs)
  exact (newtonSeq_affineCovariant hf hinv hcov hzero hHat (h₁.trans_lt hstep)
    ((ball_subset_ball h₁).trans hball)).2.2

end TauCeti
