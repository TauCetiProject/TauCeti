/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.Complex.Wirtinger.BeltramiDistortion

/-!
# Beltrami coefficient and dilatation of a change of periods

Let `τ σ : ℍ` and suppose a real-linear map `A` sends `1` to `c ≠ 0` and `τ` to `c * σ`.
Then `A` has positive determinant and its Beltrami coefficient is `(τ - σ) / (σ - conj τ)`.
This is the negative of the disc coordinate of `σ` centred at `τ`. Its modulus is
`tanh (dist τ σ / 2)`, so the logarithm of the sharp stretch ratio is `dist τ σ`.

## Main declarations

* `LinearMap.det_pos_of_apply_period` proves positivity of the determinant.
* `LinearMap.coe_beltramiCoeff_of_apply_period` computes the Beltrami coefficient.
* `LinearMap.coe_beltramiCoeff_eq_neg_discCoordinate_of_apply_period` identifies the coefficient
  with the negative disc coordinate.
* `LinearMap.norm_coe_beltramiCoeff_of_apply_period` computes its modulus.
* `LinearMap.log_norm_div_minimalStretch_of_apply_period` gives the logarithm of the ratio of the
  greatest and least stretches on the unit circle.

## References

The period calculation uses the [affine lift computation][period-beltrami] and
[simplification of its coefficient][period-parameter] in Lean Low-Dimensional Topology.
Both reference modules are distributed under that project's [Apache License 2.0][reference-license].

[period-beltrami]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOnePeriodBeltrami.lean#L24-L45
[period-parameter]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneWeilPeterssonParameter.lean#L54-L67
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open TauCeti UpperHalfPlane
open scoped ComplexConjugate

namespace LinearMap

variable {τ σ : ℍ} (A : ℂ →ₗ[ℝ] ℂ)

/-- If `A τ = A 1 * σ`, the conjugate-linear coefficient of `A` is its complex-linear
coefficient times the negative of the disc coordinate of `σ` centred at `τ`. -/
theorem conjCoeff_eq_neg_discCoordinate_mul_of_apply_period (hperiod : A τ = A 1 * σ) :
    A.conjCoeff = -discCoordinate τ σ * A.complexCoeff := by
  have happly (z : ℂ) : A z = z * A.complexCoeff + conj z * A.conjCoeff := by
    simpa only [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, smul_eq_mul] using
      DFunLike.congr_fun A.eq_wirtingerPartsCLM z
  have h₁ : A 1 = A.complexCoeff + A.conjCoeff := by
    simpa only [map_one, one_mul] using happly 1
  rw [happly (τ : ℂ), h₁] at hperiod
  rw [discCoordinate_def, ← neg_div, neg_sub, div_mul_eq_mul_div,
    eq_div_iff (coe_sub_conj_ne_zero τ σ)]
  linear_combination -hperiod

/-- A real-linear map sending `(1, τ)` to `(c, c * σ)` with `c ≠ 0` has positive determinant. -/
theorem det_pos_of_apply_period (h₁ : A 1 ≠ 0) (hperiod : A τ = A 1 * σ) : 0 < A.det := by
  have hb := A.conjCoeff_eq_neg_discCoordinate_mul_of_apply_period hperiod
  have ha : A.complexCoeff ≠ 0 := by
    intro hzero
    apply h₁
    rw [A.eq_wirtingerPartsCLM, hb, hzero, mul_zero, wirtingerPartsCLM_zero,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply]
  rw [A.eq_wirtingerPartsCLM, det_wirtingerPartsCLM_pos_iff, hb, norm_mul, norm_neg]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr ha) (norm_discCoordinate_lt_one τ σ)

/-- The Beltrami coefficient of a change of periods is the negative disc coordinate of the
target period ratio, centred at the source period ratio. -/
theorem coe_beltramiCoeff_eq_neg_discCoordinate_of_apply_period (hA : 0 < A.det)
    (hperiod : A τ = A 1 * σ) : (A.beltramiCoeff hA : ℂ) = -discCoordinate τ σ := by
  rw [beltramiCoeff_def, A.conjCoeff_eq_neg_discCoordinate_mul_of_apply_period hperiod,
    mul_div_cancel_right₀ _ (complexCoeff_ne_zero hA)]

/-- The Beltrami coefficient of a change of periods from `(1, τ)` to `(c, c * σ)` is
`(τ - σ) / (σ - conj τ)`. -/
theorem coe_beltramiCoeff_of_apply_period (hA : 0 < A.det) (hperiod : A τ = A 1 * σ) :
    (A.beltramiCoeff hA : ℂ) = ((τ : ℂ) - σ) / ((σ : ℂ) - conj (τ : ℂ)) := by
  rw [A.coe_beltramiCoeff_eq_neg_discCoordinate_of_apply_period hA hperiod, discCoordinate_def,
    ← neg_div, neg_sub]

/-- The modulus of the Beltrami coefficient is the hyperbolic tangent of half the distance
between the source and target period ratios. -/
theorem norm_coe_beltramiCoeff_of_apply_period (hA : 0 < A.det) (hperiod : A τ = A 1 * σ) :
    ‖(A.beltramiCoeff hA : ℂ)‖ = Real.tanh (dist τ σ / 2) := by
  rw [A.coe_beltramiCoeff_eq_neg_discCoordinate_of_apply_period hA hperiod, norm_neg,
    norm_discCoordinate, dist_comm σ τ]

/-- The logarithm of the ratio of the maximum to the minimum stretch of a change of periods
equals the hyperbolic distance between the source and target period ratios. -/
theorem log_norm_div_minimalStretch_of_apply_period (h₁ : A 1 ≠ 0) (hperiod : A τ = A 1 * σ) :
    Real.log (‖A.toContinuousLinearMap‖ / A.minimalStretch) = dist τ σ := by
  rw [A.log_norm_div_minimalStretch_eq_two_mul_artanh (A.det_pos_of_apply_period h₁ hperiod),
    A.norm_coe_beltramiCoeff_of_apply_period _ hperiod, Real.artanh_tanh]
  ring

end LinearMap
