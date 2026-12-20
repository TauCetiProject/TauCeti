/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The stretch ratio in terms of the Beltrami coefficient

For a real-linear map `A` of `ℂ` of positive determinant, the ratio `K` of its greatest and least
stretches on the unit circle is `(1 + ‖μ‖) / (1 - ‖μ‖)`, where `μ` is its Beltrami coefficient.
Thus `log K = 2 * artanh ‖μ‖`.

## Main declarations

* `LinearMap.norm_div_minimalStretch_eq_of_det_pos` gives the sharp stretch ratio.
* `LinearMap.log_norm_div_minimalStretch_eq_two_mul_artanh` gives its logarithm.
-/

public section

open TauCeti

namespace LinearMap

/-- The ratio of the maximum to the minimum stretch of a real-linear map of `ℂ` of positive
determinant is `(1 + ‖μ‖) / (1 - ‖μ‖)` for its Beltrami coefficient `μ`. -/
theorem norm_div_minimalStretch_eq_of_det_pos (A : ℂ →ₗ[ℝ] ℂ) (hA : 0 < A.det) :
    ‖A.toContinuousLinearMap‖ / A.minimalStretch =
      (1 + ‖(A.beltramiCoeff hA : ℂ)‖) / (1 - ‖(A.beltramiCoeff hA : ℂ)‖) := by
  have ha := norm_ne_zero_iff.mpr (complexCoeff_ne_zero hA)
  conv_lhs =>
    rw [A.eq_wirtingerPartsCLM, toContinuousLinearMap_coe, norm_wirtingerPartsCLM,
      minimalStretch_wirtingerPartsCLM, abs_of_pos (sub_pos.mpr
        (norm_conjCoeff_lt_norm_complexCoeff hA))]
  rw [beltramiCoeff_def, norm_div, ← div_self ha, ← add_div, ← sub_div,
    div_div_div_cancel_right₀ ha]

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
