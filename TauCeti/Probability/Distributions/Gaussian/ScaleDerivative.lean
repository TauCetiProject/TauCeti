/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Derivative of a Gaussian average in the standard deviation

Let `X` be a random variable, `z` a standard Gaussian variable independent of `X`, and `f` a twice
differentiable function with bounded second derivative. If `f(X)` and `f'(X)` are integrable, then

`(d/dw) E f(X + w z) = w E f''(X + w z)`

for every real `w`: differentiation under the integral sign gives `E z f'(X + w z)`, and Gaussian
integration by parts in `z` turns this into the right side. In terms of the variance `v = w²` this
is the heat equation `(d/dv) E f(X + √v z) = (1/2) E f''(X + √v z)`. The version in `w` needs no
condition `v > 0`, and the chain rule gives the derivative along any differentiable family of
standard deviations.

## Main results

* `TauCeti.Probability.integrable_comp_add_mul_gaussianReal`: `f(X + w z)` is integrable.
* `TauCeti.Probability.hasDerivAt_integral_comp_add_mul_gaussianReal`: the derivative above.

## References

The derivative is adapted from LML (<https://github.com/anhhuyalex/LML> at commit
fcfd23b5eee87aeff718481513e4153601193088, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Moments/GaussianAffineDerivative.lean`
(`hasDerivAt_integral_comp_affine_gaussianReal_smul`), which treats a constant `X`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω F : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → ℝ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' f'' : ℝ → F} {C : ℝ}

/-- By the mean value inequality, a function with a bounded derivative grows at most linearly. -/
private theorem norm_deriv_add_le (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hC : ∀ y, ‖f'' y‖ ≤ C)
    (x u : ℝ) : ‖f' (x + u)‖ ≤ ‖f' x‖ + C * |u| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hf' y).hasDerivWithinAt) (fun y _ ↦ hC y) (Set.mem_univ x) (Set.mem_univ (x + u))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h
  exact (norm_le_insert' _ _).trans (by gcongr)

omit [NormedSpace ℝ F] in
/-- The function dominating the derivative of `f (X + w z)` in `w`. -/
private theorem integrable_dominating (hf'X : Integrable (fun ω ↦ f' (X ω)) ν) (K : ℝ) :
    Integrable (fun p : Ω × ℝ ↦ ‖f' (X p.1)‖ * |p.2| + K * p.2 ^ 2)
      (ν.prod (gaussianReal 0 1)) := by
  have hz : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
    simpa using (integrable_pow_gaussianReal 0 1 1).abs
  exact (hf'X.norm.mul_prod hz).add
    (((integrable_pow_gaussianReal 0 1 2).const_mul K).comp_snd ν)

/-- Let `z` be a standard Gaussian variable independent of `X`, and let `f` have a bounded second
derivative. If `f(X)` and `f'(X)` are integrable, then so is `f(X + w z)`. -/
theorem integrable_comp_add_mul_gaussianReal
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hC : ∀ y, ‖f'' y‖ ≤ C) (hX : AEMeasurable X ν) (hfX : Integrable (fun ω ↦ f (X ω)) ν)
    (hf'X : Integrable (fun ω ↦ f' (X ω)) ν) (w : ℝ) :
    Integrable (fun p : Ω × ℝ ↦ f (X p.1 + w * p.2)) (ν.prod (gaussianReal 0 1)) := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y ↦ (hf y).continuousAt
  have hm : AEMeasurable (fun p : Ω × ℝ ↦ X p.1 + w * p.2) (ν.prod (gaussianReal 0 1)) :=
    hX.comp_fst.add (by fun_prop)
  refine ((hfX.norm.comp_fst (gaussianReal 0 1)).add
    ((integrable_dominating hf'X (C * |w|)).const_mul |w|)).mono'
    (hfc.comp_aestronglyMeasurable hm.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  -- The mean value inequality on the segment between `X` and `X + w z`.
  have h := (convex_uIcc (X p.1) (X p.1 + w * p.2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ‖f' (X p.1)‖ + C * |w * p.2|) (fun y _ ↦ (hf y).hasDerivWithinAt) (fun y hy ↦ by
      have := norm_deriv_add_le hf' hC (X p.1) (y - X p.1)
      rw [add_sub_cancel] at this
      have hy : |y - X p.1| ≤ |w * p.2| := by simpa using Set.abs_sub_left_of_mem_uIcc hy
      linarith [mul_le_mul_of_nonneg_left hy hC₀])
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul] at h
  have h' := norm_le_insert' (f (X p.1 + w * p.2)) (f (X p.1))
  simp only [Pi.add_apply]
  rw [← sq_abs p.2]
  linarith

/-- Differentiation of `E f(X + w z)` in `w` under the integral sign. -/
private theorem integrable_and_hasDerivAt_integral_smul
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hC : ∀ y, ‖f'' y‖ ≤ C) (hX : AEMeasurable X ν) (hfX : Integrable (fun ω ↦ f (X ω)) ν)
    (hf'X : Integrable (fun ω ↦ f' (X ω)) ν) (w : ℝ) :
    Integrable (fun p : Ω × ℝ ↦ p.2 • f' (X p.1 + w * p.2)) (ν.prod (gaussianReal 0 1)) ∧
      HasDerivAt (fun w ↦ ∫ p, f (X p.1 + w * p.2) ∂ν.prod (gaussianReal 0 1))
        (∫ p, p.2 • f' (X p.1 + w * p.2) ∂ν.prod (gaussianReal 0 1)) w := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hfc' : Continuous f' := continuous_iff_continuousAt.2 fun y ↦ (hf' y).continuousAt
  have hm : AEMeasurable (fun p : Ω × ℝ ↦ X p.1 + w * p.2) (ν.prod (gaussianReal 0 1)) :=
    hX.comp_fst.add (by fun_prop)
  have hint := integrable_comp_add_mul_gaussianReal hf hf' hC hX hfX hf'X
  -- Differentiate under the integral sign, for standard deviations within distance one of `w`.
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w p ↦ p.2 • f' (X p.1 + w * p.2)) (Metric.ball_mem_nhds w one_pos)
    (.of_forall fun w ↦ (hint w).aestronglyMeasurable) (hint w)
    (measurable_snd.aestronglyMeasurable.smul
      (hfc'.comp_aestronglyMeasurable hm.aestronglyMeasurable))
    (.of_forall fun p y hy ↦ by
      have hy : |y| ≤ |w| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        linarith [abs_sub_abs_le_abs_sub y w]
      calc ‖p.2 • f' (X p.1 + y * p.2)‖
          ≤ |p.2| * (‖f' (X p.1)‖ + C * ((|w| + 1) * |p.2|)) := by
            rw [norm_smul, Real.norm_eq_abs]
            gcongr
            refine (norm_deriv_add_le hf' hC _ _).trans ?_
            rw [abs_mul]
            gcongr
        _ = ‖f' (X p.1)‖ * |p.2| + C * (|w| + 1) * p.2 ^ 2 := by
            rw [← sq_abs p.2]
            ring)
    (integrable_dominating hf'X (C * (|w| + 1)))
    (.of_forall fun p y _ ↦ by
      simpa [Function.comp_def] using (hf (X p.1 + y * p.2)).scomp y
        (((hasDerivAt_id y).mul_const p.2).const_add (X p.1)))

/-- **Derivative of a Gaussian average in the standard deviation.** Let `z` be a standard Gaussian
variable independent of `X`, and let `f` have a bounded second derivative `f''`. If `f(X)` and
`f'(X)` are integrable, then `(d/dw) E f(X + w z) = w E f''(X + w z)` for every real `w`. -/
theorem hasDerivAt_integral_comp_add_mul_gaussianReal
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hC : ∀ y, ‖f'' y‖ ≤ C) (hX : AEMeasurable X ν) (hfX : Integrable (fun ω ↦ f (X ω)) ν)
    (hf'X : Integrable (fun ω ↦ f' (X ω)) ν) (w : ℝ) :
    HasDerivAt (fun w ↦ ∫ p, f (X p.1 + w * p.2) ∂ν.prod (gaussianReal 0 1))
      (w • ∫ p, f'' (X p.1 + w * p.2) ∂ν.prod (gaussianReal 0 1)) w := by
  by_cases hF : CompleteSpace F
  -- In a space that is not complete, every Bochner integral has the value `0`.
  swap
  · simpa only [integral_of_not_completeSpace hF, smul_zero] using hasDerivAt_const w (0 : F)
  have hfm'' : StronglyMeasurable f'' := by
    rw [← funext fun y ↦ (hf' y).deriv]
    exact stronglyMeasurable_deriv f'
  have hm : AEMeasurable (fun p : Ω × ℝ ↦ X p.1 + w * p.2) (ν.prod (gaussianReal 0 1)) :=
    hX.comp_fst.add (by fun_prop)
  obtain ⟨hint', hderiv⟩ := integrable_and_hasDerivAt_integral_smul hf hf' hC hX hfX hf'X w
  -- Integrate by parts in the Gaussian variable.
  have hd (ω : Ω) (z : ℝ) :
      HasDerivAt (fun z ↦ f' (X ω + w * z)) (w • f'' (X ω + w * z)) z := by
    simpa [Function.comp_def] using
      (hf' (X ω + w * z)).scomp z (((hasDerivAt_id z).const_mul w).const_add (X ω))
  have hint'' : Integrable (fun p : Ω × ℝ ↦ w • f'' (X p.1 + w * p.2))
      (ν.prod (gaussianReal 0 1)) :=
    (Integrable.of_bound (hfm''.aestronglyMeasurable.comp_aemeasurable hm) C
      (.of_forall fun p ↦ hC _)).smul w
  have hparts := integral_prod_gaussianReal_sub_smul_eq_smul_integral_deriv (ν := ν) 0 1
    (fun ω z ↦ f' (X ω + w * z)) (fun ω z ↦ (hd ω z).differentiableAt) (by simpa using hint')
    (by simpa only [(hd _ _).deriv] using hint'')
  simp only [(hd _ _).deriv, sub_zero, NNReal.coe_one, one_smul, integral_smul] at hparts
  exact hderiv.congr_deriv hparts

end TauCeti.Probability
