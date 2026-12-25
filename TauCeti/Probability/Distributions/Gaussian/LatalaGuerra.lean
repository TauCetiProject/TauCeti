/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Anderson
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Latała–Guerra monotonicity lemma

Let `z` be a standard Gaussian variable, `h` a real number, and `f` an even function that is
nondecreasing on `[0, ∞)`. If `f (c y) < c² f(y)` for all `c > 1` and `y ≠ 0`, and the averages
below are finite, then `E f(z √x + h) / x` is strictly decreasing in `x > 0`. For `f = tanh²` this
is the lemma of Latała and Guerra behind the uniqueness of the solution of the replica-symmetric
equation of the Sherrington–Kirkpatrick model.

The usual proof differentiates in `x` and integrates by parts. Here we rescale instead: for
`c ≥ 1`, write `c w z + h = c (w z + h / c)`. The scaling hypothesis takes out the factor `c²`, and
Anderson's inequality replaces the smaller shift `h / c` by `h`. So `f` need not be continuous.

## Main results

* `TauCeti.Probability.integral_gaussianReal_comp_mul_mul_add_lt`: if `f (c y) < K f(y)` for
  `y ≠ 0` and `f(w z + h)` is integrable, then `E f(c w z + h) < K E f(w z + h)`, unless
  `w = h = 0`.
* `TauCeti.Probability.strictAntiOn_integral_gaussianReal_comp_sqrt_mul_add_div`: the
  **Latała–Guerra lemma**.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic Examples*, Springer, 2011,
  Proposition A.14.1.

The proof by differentiation, for the square `f = φ²` of a bounded odd `C¹` function `φ`, is in LML
(<https://github.com/anhhuyalex/LML> at commit fcfd23b5eee87aeff718481513e4153601193088,
Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Distributions/Gaussian/LatalaGuerra.lean`
(`strictAntiOn_integral_sq_comp_sqrt_div`).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {f : ℝ → ℝ}

/-- **Rescaling a Gaussian average under a fixed shift.** Let `f` be even, and nondecreasing on
`[0, ∞)`, with `f (c y) < K f(y)` for all `y ≠ 0`, where `c ≥ 1`. If `f(w z + h)` is integrable for
a standard Gaussian `z`, then `E f(c w z + h) < K E f(w z + h)`, unless `w` and `h` both vanish. -/
theorem integral_gaussianReal_comp_mul_mul_add_lt (hfe : f.Even) (hfm : MonotoneOn f (Ici 0))
    {c K : ℝ} (hc : 1 ≤ c) (hscale : ∀ y ≠ 0, f (c * y) < K * f y) {w h : ℝ}
    (hwh : w ≠ 0 ∨ h ≠ 0) (hint : Integrable (fun z ↦ f (w * z + h)) (gaussianReal 0 1)) :
    ∫ z, f (c * w * z + h) ∂gaussianReal 0 1 < K * ∫ z, f (w * z + h) ∂gaussianReal 0 1 := by
  have hfq := hfe.quasiconvexOn_univ hfm
  have hfmeas : Measurable f := measurable_of_Iic fun r ↦ by
    simpa only [mem_univ, true_and] using! (hfq r).ordConnected.measurableSet
  have hmap : (gaussianReal 0 1).map (w * ·) = gaussianReal 0 (.mk (w ^ 2) (sq_nonneg w)) :=
    gaussianReal_zero_one_map_const_mul w rfl
  have hne : ∀ᵐ y ∂gaussianReal 0 (.mk (w ^ 2) (sq_nonneg w)), h + c • y ≠ 0 := by
    have hc₀ : c ≠ 0 := by positivity
    rcases eq_or_ne w 0 with rfl | hw
    · have hh := hwh.resolve_left (· rfl)
      simp [hh]
    · have := nullSingletonClass_gaussianReal (μ := 0) (v := .mk (w ^ 2) (sq_nonneg w))
        (by simpa [← NNReal.coe_ne_zero] using hw)
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-h / c))] with y hy h₀
      refine Set.mem_compl_singleton_iff.1 hy ((eq_div_iff hc₀).2 ?_)
      rw [smul_eq_mul] at h₀
      linarith
  have hmeas₁ : Measurable fun y ↦ f (h + y) := by fun_prop
  have hmeas₂ : Measurable fun y ↦ f (h + c • y) := by fun_prop
  have hlt := hfq.integral_add_smul_lt hfmeas hfe (fun _ ↦ hasPrekopaLeindler_gaussianReal 0 _) hc
    hscale hne (by
      rw [← hmap, integrable_map_measure hmeas₁.aestronglyMeasurable (by fun_prop)]
      simpa only [Function.comp_def, add_comm h] using hint)
  rw [← hmap, integral_map (by fun_prop) hmeas₂.aestronglyMeasurable,
    integral_map (by fun_prop) hmeas₁.aestronglyMeasurable] at hlt
  simpa only [smul_eq_mul, add_comm h, mul_assoc] using hlt

/-- **The Latała–Guerra lemma.** Let `f` be even, and nondecreasing on `[0, ∞)`, with
`f (c y) < c² f(y)` for all `c > 1` and `y ≠ 0`; for example `f = tanh²`. Let `z` be a standard
Gaussian and `h` a shift for which every `f(√x z + h)` with `x > 0` is integrable. Then the ratio
`E f(√x z + h) / x` is strictly decreasing in `x > 0`. -/
theorem strictAntiOn_integral_gaussianReal_comp_sqrt_mul_add_div (hfe : f.Even)
    (hfm : MonotoneOn f (Ici 0))
    (hscale : ∀ c > 1, ∀ y ≠ 0, f (c * y) < c ^ 2 * f y) {h : ℝ}
    (hint : ∀ x > 0, Integrable (fun z ↦ f (√x * z + h)) (gaussianReal 0 1)) :
    StrictAntiOn (fun x ↦ (∫ z, f (√x * z + h) ∂gaussianReal 0 1) / x) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  have hc : 1 < √(y / x) := by rwa [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hx]
  have hlt := integral_gaussianReal_comp_mul_mul_add_lt hfe hfm hc.le (hscale _ hc)
    (h := h) (.inl (Real.sqrt_pos.2 hx).ne') (hint x hx)
  rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hx.ne',
    Real.sq_sqrt (by positivity)] at hlt
  rw [div_lt_iff₀ hy]
  exact hlt.trans_eq (by ring)

end TauCeti.Probability
