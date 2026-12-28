/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion

/-!
# Logarithmic stretch ratio in terms of the Beltrami coefficient

For a real-linear map `A` of `ℂ` of positive determinant, let `K` be the ratio of its greatest
and least stretches on the unit circle. The formula
`LinearMap.norm_div_minimalStretch_eq_of_det_pos` gives `K = (1 + ‖μ‖) / (1 - ‖μ‖)` for its
Beltrami coefficient `μ`. Then `log K = 2 * artanh ‖μ‖`.

## Main declaration

* `LinearMap.log_norm_div_minimalStretch_eq_two_mul_artanh` gives the logarithmic stretch ratio.
-/

public section

namespace LinearMap

/-- The logarithm of the sharp stretch ratio of a real-linear map of `ℂ` of positive determinant
is twice the inverse hyperbolic tangent of the modulus of its Beltrami coefficient. -/
theorem log_norm_div_minimalStretch_eq_two_mul_artanh (A : ℂ →ₗ[ℝ] ℂ) (hA : 0 < A.det) :
    Real.log (‖A.toContinuousLinearMap‖ / A.minimalStretch) =
      2 * Real.artanh ‖(A.beltramiCoeff hA : ℂ)‖ := by
  have hμ : ‖(A.beltramiCoeff hA : ℂ)‖ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(neg_nonpos.mpr zero_le_one).trans (norm_nonneg _),
      (mem_ball_zero_iff.mp (A.beltramiCoeff hA).property).le⟩
  rw [A.norm_div_minimalStretch_eq_of_det_pos hA, Real.artanh_eq_half_log hμ]
  ring

end LinearMap
