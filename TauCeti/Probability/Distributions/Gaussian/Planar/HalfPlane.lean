/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.HasLaw

/-!
# Gaussian mass of a planar half-plane

Under two independent standard Gaussian coordinates, the half-plane `b * x + y ≤ s` has
mass `Φ(s / √(1 + b²))`, where `s / √(1 + b²)` is the signed Euclidean distance of its
boundary line from the origin. The linear combination `b * x + y` is a centred Gaussian of
variance `1 + b²`, so this is its standardized CDF.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The half-plane `b * x + y ≤ s` has mass `Φ(s / √(1 + b²))` under the product of two
standard Gaussians, for every real slope `b` and intercept `s`. -/
theorem measureReal_prod_gaussianReal_halfPlane (b s : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {z : ℝ × ℝ | b * z.1 + z.2 ≤ s} =
      cdf (gaussianReal 0 1) (s / √(1 + b ^ 2)) := by
  have hX := gaussianReal_const_mul (measurePreserving_fst (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1)).hasLaw b
  have hY := (measurePreserving_snd (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1)).hasLaw
  have hi := indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (X := fun x : ℝ ↦ b * x) (Y := id) (by fun_prop) measurable_id
  have hZ : HasLaw (fun z : ℝ × ℝ ↦ b * z.1 + z.2)
      (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b) + 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [mul_zero, mul_one, zero_add, Pi.add_def, id_eq] using
      gaussianReal_add_gaussianReal_of_indepFun hi hX hY
  rw [hZ.measureReal_le_eq_cdf, cdf_gaussianReal_eq_cdf_zero_one 0 (by positivity)]
  simp only [sub_zero, NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, add_comm]

end TauCeti.Probability
