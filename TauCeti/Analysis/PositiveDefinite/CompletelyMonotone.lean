/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel
import TauCeti.Analysis.PositiveDefinite.Integral

/-!
# Completely monotone functions of the squared norm are positive definite

By Bernstein's theorem a continuous completely monotone function `f` on `[0, ∞)` is a mixture of
the exponentials `t ↦ e^{−rt}`, so `x ↦ f(‖x‖²)` is a mixture of the Gaussians `e^{−r‖x‖²}` and
hence positive definite on any real inner product space. Since `t ↦ e^{−c√t}` is completely
monotone for `c ≥ 0`, the exponential covariance `x ↦ e^{−c‖x‖}` is positive definite as well.

## Main results

* `TauCeti.isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi`:
  `x ↦ f(‖x‖²)` is positive definite for a continuous completely monotone `f`.
* `TauCeti.isPositiveDefiniteSub_exp_neg_mul_norm`: `x ↦ e^{−c‖x‖}` is positive definite for
  `c ≥ 0`.

The first result and its proof follow `MSSS/RandomFields/Isotropic.lean`, the second
`MSSS/RandomFields/SpaceTime.lean`, of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).

## References

* E. Spodarev (ed.), *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in
  Mathematics 2068, Springer, 2013, Theorem 9.14.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace TauCeti

/-- A continuous completely monotone function of the squared norm is positive definite on a real
inner product space: by Bernstein's theorem it is a mixture of the Gaussians `e^{−r‖x‖²}`. -/
theorem isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ℝ → ℝ}
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    IsPositiveDefiniteSub fun x : E ↦ (f (‖x‖ ^ 2) : ℂ) := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hf
  have := hμ.isFiniteMeasure
  have hpd (r : ℝ≥0) : IsPositiveDefiniteSub fun x : E ↦
      ((Real.exp (-(‖x‖ ^ 2 * (r : ℝ))) : ℝ) : ℂ) := by
    apply isPositiveDefiniteSub_iff_posSemidef.mpr
    -- the Gaussian lemma writes the exponent as `r ‖a - b‖²`
    have h (a b : E) : ((Real.exp (-(‖a - b‖ ^ 2 * (r : ℝ))) : ℝ) : ℂ) =
        Complex.exp (-((r : ℝ) * ‖a - b‖ ^ 2 : ℝ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    simp only [h]
    exact posSemidef_cexp_neg_mul_sq_norm (V := E) r.coe_nonneg
  convert isPositiveDefiniteSub_integral (μ := μ) hpd
    (fun x ↦ (integrable_exp_neg_mul μ (sq_nonneg ‖x‖)).ofReal) using 2 with x
  rw [hμ.eq_laplaceTransform (sq_nonneg _), laplaceTransform_apply, integral_complex_ofReal]

/-- The exponential covariance `x ↦ e^{−c‖x‖}`, `c ≥ 0`, is positive definite on a real inner
product space: `t ↦ e^{−c√t}` is continuous completely monotone. -/
theorem isPositiveDefiniteSub_exp_neg_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveDefiniteSub fun x : E ↦ (Real.exp (-c * ‖x‖) : ℂ) := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow hc
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using
    isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi (E := E) hcm

end TauCeti
