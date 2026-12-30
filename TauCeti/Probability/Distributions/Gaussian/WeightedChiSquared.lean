/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Weighted sums of squares of Gaussian coordinates: rotation, mean and upper tail

A quadratic statistic of a standard Gaussian vector is, in the coordinates of an orthonormal
eigenbasis, a weighted sum of squares `∑ j, w j * c j ^ 2` of independent standard Gaussian
variables. This file provides the change of coordinates, the mean, and an exponential bound for the
upper tail when the weights lie in `[0, 1]`. The moment-generating function and the variance are in
`TauCeti.Probability.Distributions.Gaussian.ChiSquared`.

## Main results

* `OrthonormalBasis.measurePreserving_inner_toLp_pi_gaussianReal`: the coordinates of a standard
  Gaussian vector in an orthonormal basis are independent standard Gaussian variables.
* `TauCeti.Probability.integrable_sum_mul_sq_pi_gaussianReal` and
  `TauCeti.Probability.integral_sum_mul_sq_pi_gaussianReal`: the weighted sum of squares is
  integrable with mean `∑ j, w j`.
* `TauCeti.Probability.measureReal_le_sum_mul_sq_pi_gaussianReal_le`: for weights in `[0, 1]`, the
  weighted sum of squares is at least `s` with probability at most `exp ((∑ j, w j) / 2 - s / 4)`.
* `OrthonormalBasis.integrable_sum_mul_sq_inner_toLp_pi_gaussianReal`,
  `OrthonormalBasis.integral_sum_mul_sq_inner_toLp_pi_gaussianReal` and
  `OrthonormalBasis.measureReal_le_sum_mul_sq_inner_toLp_pi_gaussianReal_le`: the same three facts
  for the coordinates of a standard Gaussian vector in an orthonormal basis.

The tail bound is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Learning/KernelAndClustering.lean` (`pi_tail_le`).
-/

public section

open MeasureTheory ProbabilityTheory

open scoped InnerProductSpace

/-- **Rotation invariance of the standard Gaussian law.** The coordinates of a standard Gaussian
vector in an orthonormal basis `e` are independent standard Gaussian variables. -/
theorem OrthonormalBasis.measurePreserving_inner_toLp_pi_gaussianReal {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ κ)) :
    MeasurePreserving (fun (c : κ → ℝ) (j : ι) ↦ ⟪e j, WithLp.toLp 2 c⟫_ℝ)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have h : (fun (c : κ → ℝ) (j : ι) ↦ ⟪e j, WithLp.toLp 2 c⟫_ℝ) =
      WithLp.ofLp ∘ e.repr ∘ WithLp.toLp 2 := by
    funext c j
    simp only [Function.comp_apply, e.repr_apply_apply]
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian, stdGaussian_map,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The square of a coordinate of a standard Gaussian vector is integrable. -/
private theorem integrable_eval_sq_pi_gaussianReal (j : ι) :
    Integrable (fun c : ι → ℝ ↦ c j ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j)).integrable_sq

/-- The weighted sum of squares `∑ j, w j * c j ^ 2` of independent standard Gaussian coordinates
is integrable. -/
theorem integrable_sum_mul_sq_pi_gaussianReal (w : ι → ℝ) :
    Integrable (fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integrable_finsetSum _ fun j _ ↦ (integrable_eval_sq_pi_gaussianReal j).const_mul _

/-- The mean of the weighted sum of squares `∑ j, w j * c j ^ 2` of independent standard Gaussian
coordinates is `∑ j, w j`. -/
@[simp]
theorem integral_sum_mul_sq_pi_gaussianReal (w : ι → ℝ) :
    ∫ c : ι → ℝ, ∑ j, w j * c j ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = ∑ j, w j := by
  rw [integral_finsetSum _ fun j _ ↦ (integrable_eval_sq_pi_gaussianReal j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using
      variance_id_gaussianReal (μ := 0) (v := 1)
  rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1)
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop), h1, mul_one]

/-- **An upper tail bound for weighted sums of Gaussian squares.** For weights `w j ∈ [0, 1]`, the
weighted sum of squares of independent standard Gaussian coordinates is at least `s` with
probability at most `exp ((∑ j, w j) / 2 - s / 4)`. -/
theorem measureReal_le_sum_mul_sq_pi_gaussianReal_le {w : ι → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∀ j, w j ≤ 1) (s : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {c | s ≤ ∑ j, w j * c j ^ 2} ≤
      Real.exp ((∑ j, w j) / 2 - s / 4) := by
  have hlt (j : ι) : 2 * (1 / 4) * w j < 1 := by linarith [hw1 j]
  -- each factor of the moment-generating function at `1 / 4` is at most `exp (w j / 2)`
  have hfac (j : ι) : (1 - 2 * (1 / 4) * w j) ^ (-1 / 2 : ℝ) ≤ Real.exp (w j / 2) := by
    have hpos : 0 < 1 - 2 * (1 / 4) * w j := by linarith [hlt j]
    have hinv : (1 - 2 * (1 / 4) * w j)⁻¹ ≤ 1 + w j := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [hw0 j, hw1 j]
    rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
    linarith [Real.one_sub_inv_le_log_of_pos hpos]
  refine (measure_ge_le_exp_mul_mgf s (by norm_num)
    ((mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w (1 / 4)).2 hlt)).trans ?_
  rw [mgf_sum_mul_sq_pi_gaussianReal hlt]
  calc Real.exp (-(1 / 4) * s) * ∏ j, (1 - 2 * (1 / 4) * w j) ^ (-1 / 2 : ℝ)
      ≤ Real.exp (-(1 / 4) * s) * ∏ j, Real.exp (w j / 2) := by
        gcongr with j
        · exact fun j _ ↦ Real.rpow_nonneg (by linarith [hlt j]) _
        · exact hfac j
    _ = Real.exp ((∑ j, w j) / 2 - s / 4) := by
        rw [← Real.exp_sum, ← Finset.sum_div, ← Real.exp_add]
        congr 1
        ring

end TauCeti.Probability

/-! ### Quadratic statistics in an orthonormal basis -/

namespace OrthonormalBasis

open TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ κ))

/-- The quadratic statistic `∑ j, w j * ⟪e j, c⟫ ^ 2` of a standard Gaussian vector `c`, for an
orthonormal basis `e`, is integrable. -/
theorem integrable_sum_mul_sq_inner_toLp_pi_gaussianReal (w : ι → ℝ) :
    Integrable (fun c : κ → ℝ ↦ ∑ j, w j * ⟪e j, WithLp.toLp 2 c⟫_ℝ ^ 2)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
  e.measurePreserving_inner_toLp_pi_gaussianReal.integrable_comp_of_integrable
    (integrable_sum_mul_sq_pi_gaussianReal w)

/-- The mean of the quadratic statistic `∑ j, w j * ⟪e j, c⟫ ^ 2` of a standard Gaussian vector `c`,
for an orthonormal basis `e`, is `∑ j, w j`. -/
@[simp]
theorem integral_sum_mul_sq_inner_toLp_pi_gaussianReal (w : ι → ℝ) :
    ∫ c : κ → ℝ, ∑ j, w j * ⟪e j, WithLp.toLp 2 c⟫_ℝ ^ 2
      ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) = ∑ j, w j := by
  have hT := e.measurePreserving_inner_toLp_pi_gaussianReal
  have hm : Measurable fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2 := by fun_prop
  rw [← integral_sum_mul_sq_pi_gaussianReal w, ← hT.map_eq,
    integral_map hT.aemeasurable hm.aestronglyMeasurable]

/-- For weights `w j ∈ [0, 1]` and an orthonormal basis `e`, the quadratic statistic
`∑ j, w j * ⟪e j, c⟫ ^ 2` of a standard Gaussian vector `c` is at least `s` with probability at most
`exp ((∑ j, w j) / 2 - s / 4)`. -/
theorem measureReal_le_sum_mul_sq_inner_toLp_pi_gaussianReal_le {w : ι → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∀ j, w j ≤ 1) (s : ℝ) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real
        {c | s ≤ ∑ j, w j * ⟪e j, WithLp.toLp 2 c⟫_ℝ ^ 2} ≤
      Real.exp ((∑ j, w j) / 2 - s / 4) :=
  (e.measurePreserving_inner_toLp_pi_gaussianReal.measureReal_preimage
    (s := {c | s ≤ ∑ j, w j * c j ^ 2})
    (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet).trans_le
      (measureReal_le_sum_mul_sq_pi_gaussianReal_le hw0 hw1 s)

end OrthonormalBasis
