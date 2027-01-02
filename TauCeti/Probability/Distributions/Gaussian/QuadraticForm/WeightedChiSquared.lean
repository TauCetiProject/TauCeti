/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Weighted sums of squares in an orthonormal basis

By Gaussian rotation invariance, the weighted sum of squared coordinates in any orthonormal
basis is integrable with mean `∑ j, w j`. For weights in `[0, 1]`, the probability that the sum
is at least `s` is at most `exp ((∑ j, w j) / 2 - s / 4)`.
-/

public section

open MeasureTheory ProbabilityTheory

open scoped InnerProductSpace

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
  exact (hT.hasLaw.integral_comp hm.aestronglyMeasurable).trans
    (integral_sum_mul_sq_pi_gaussianReal w)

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
