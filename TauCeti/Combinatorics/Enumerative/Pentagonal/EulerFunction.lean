/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Analytic.PowerSubstitution
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# The Taylor series of the Euler function

The pentagonal series gives the analytic expansion of the Euler function on the open unit ball,
allowing Euler products to be compared with formal power series over other coefficient rings.
Positive power substitution expands every exponent of this series by the same factor.

## Main results

* `TauCeti.eulerFunction_zero`, `TauCeti.eulerFunction_one`: the Euler function is one at zero, and
  zero at one, where its defining series diverges.
* `TauCeti.eulerFunction_ne_zero`: the Euler function has no zero on the open unit ball.
* `TauCeti.tprod_one_sub_pow_odd_eq_eulerFunction_div`,
  `TauCeti.tprod_one_add_pow_even_eq_eulerFunction_div`: the products `∏_{n ≥ 0} (1 - x^{2n+1})` and
  `∏_{n ≥ 1} (1 + x^{2n})` are the quotients `E(x) / E(x²)` and `E(x⁴) / E(x²)` of values of the
  Euler function `E`.
* `TauCeti.differentiableOn_eulerFunction`: the Euler function is differentiable there.
* `TauCeti.analyticAt_eulerFunction_comp_pow`: every natural power substitution is analytic
  at zero, including the constant substitution with exponent zero.
* `TauCeti.taylorSeries_eulerFunction`: the Euler function has the pentagonal Taylor series.
* `TauCeti.taylorSeries_eulerFunction_comp_pow`: positive power substitution expands the
  pentagonal Taylor series.
-/

public section

open PowerSeries

namespace TauCeti

/-- The Euler function takes the value one at zero. -/
@[simp]
theorem eulerFunction_zero {R : Type*} [NormedCommRing R] : eulerFunction (0 : R) = 1 := by
  rw [eulerFunction_def, tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro n hn
    simp [zero_pow hn]

/-- The Euler function takes the value zero at one, where its defining series diverges. -/
@[simp]
theorem eulerFunction_one {R : Type*} [NormedCommRing R] : eulerFunction (1 : R) = 0 := by
  nontriviality R
  rw [eulerFunction_eq_tsum_pentagonal]
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  have hnorm (k : ℤ) : ‖((k.negOnePow : ℤ) : R) * 1 ^ pentagonal k‖ = ‖(1 : R)‖ := by
    obtain hk | hk := Int.units_eq_one_or k.negOnePow <;> simp [hk]
  have h₀ := h.tendsto_cofinite_zero.norm
  simp only [hnorm, norm_zero, tendsto_const_nhds_iff, norm_eq_zero, one_ne_zero] at h₀

/-- The Euler function has no zero on the open unit ball of a complete normed field: no factor of
the convergent product `∏_{n ≥ 0} (1 - x^{n+1})` vanishes. -/
theorem eulerFunction_ne_zero {K : Type*} [NormedField K] [CompleteSpace K] {x : K}
    (hx : ‖x‖ < 1) : eulerFunction x ≠ 0 := by
  rw [eulerFunction_eq_tprod hx]
  exact tprod_one_sub_pow_ne_zero hx

/-- The product over the odd powers as a quotient of values of the Euler function `E`:
`∏_{n ≥ 0} (1 - x^{2n+1}) = E(x) / E(x²)` for `‖x‖ < 1`. -/
theorem tprod_one_sub_pow_odd_eq_eulerFunction_div {K : Type*} [NormedField K] [CompleteSpace K]
    {x : K} (hx : ‖x‖ < 1) :
    ∏' n : ℕ, (1 - x ^ (2 * n + 1)) = eulerFunction x / eulerFunction (x ^ 2) := by
  have hx₂ := norm_pow_lt_one hx two_ne_zero
  rw [eq_div_iff (eulerFunction_ne_zero hx₂), eulerFunction_eq_tprod hx,
    eulerFunction_eq_tprod hx₂, tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hx]

/-- The product over the positive even powers as a quotient of values of the Euler function `E`:
`∏_{n ≥ 1} (1 + x^{2n}) = E(x⁴) / E(x²)` for `‖x‖ < 1`. -/
theorem tprod_one_add_pow_even_eq_eulerFunction_div {K : Type*} [NormedField K] [CompleteSpace K]
    {x : K} (hx : ‖x‖ < 1) :
    ∏' n : ℕ, (1 + x ^ (2 * n + 2)) = eulerFunction (x ^ 4) / eulerFunction (x ^ 2) := by
  have hx₂ := norm_pow_lt_one hx two_ne_zero
  have h := tprod_one_add_pow_mul_tprod_one_sub_pow hx₂
  rw [← eulerFunction_eq_tprod hx₂, ← eulerFunction_eq_tprod (norm_pow_lt_one hx₂ two_ne_zero)] at h
  rw [eq_div_iff (eulerFunction_ne_zero hx₂)]
  simpa only [← pow_mul, mul_add, mul_one] using h

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The Euler function is represented on the open unit ball by the pentagonal series. -/
theorem hasFPowerSeriesOnBall_eulerFunction : HasFPowerSeriesOnBall (eulerFunction : 𝕜 → 𝕜)
    (.ofScalars 𝕜 (fun n ↦ (pentagonalSeries 𝕜).coeff n)) 0 1 := by
  have hrad := PowerSeries.le_radius_of_bound (f := pentagonalSeries 𝕜) 1 (r := 1) (fun n ↦ by
    simp only [NNReal.coe_one, one_pow, mul_one]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      simp [Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn])
  refine ⟨?_, by norm_num, ?_⟩
  · simpa [PowerSeries.radius_eq_radius_ofScalars 𝕜] using hrad
  · intro q hq
    have hqn : ‖q‖ < 1 := by
      simpa using ENNReal.toReal_strict_mono (by simp) (mem_eball_zero_iff.mp hq)
    simpa [smul_eq_mul, mul_comm] using hasSum_eulerFunction_pentagonalSeries hqn

/-- The Euler function is differentiable on the open unit ball. -/
theorem differentiableOn_eulerFunction :
    DifferentiableOn 𝕜 (eulerFunction : 𝕜 → 𝕜) (Metric.ball 0 1) := by
  simpa only [← Metric.eball_ofReal, ENNReal.ofReal_one] using
    hasFPowerSeriesOnBall_eulerFunction.differentiableOn

/-- The Euler function is analytic at zero. -/
theorem analyticAt_eulerFunction_zero : AnalyticAt 𝕜 (eulerFunction : 𝕜 → 𝕜) 0 :=
  hasFPowerSeriesOnBall_eulerFunction.analyticAt

/-- The Euler function composed with any natural power is analytic at zero. For exponent zero,
the composition is constant. -/
theorem analyticAt_eulerFunction_comp_pow (k : ℕ) :
    AnalyticAt 𝕜 (fun q : 𝕜 ↦ eulerFunction (q ^ k)) 0 := by
  by_cases hk : k = 0
  · simpa [hk] using
      (analyticAt_const : AnalyticAt 𝕜 (fun _ : 𝕜 ↦ eulerFunction (1 : 𝕜)) 0)
  · exact analyticAt_eulerFunction_zero.comp_of_eq (by fun_prop) (zero_pow hk)

/-- The Taylor series of the Euler function at zero is the pentagonal series. -/
@[simp]
theorem taylorSeries_eulerFunction :
    taylorSeries (eulerFunction : 𝕜 → 𝕜) 0 = pentagonalSeries 𝕜 := by
  ext n
  simpa using
    (hasFPowerSeriesOnBall_eulerFunction (𝕜 := 𝕜)).hasFPowerSeriesAt.coeff_taylorSeries n

/-- The Taylor series of the Euler function after a positive power substitution is obtained by
expanding the exponents of the pentagonal series by the same factor. -/
@[simp]
theorem taylorSeries_eulerFunction_comp_pow (k : ℕ) (hk : k ≠ 0) :
    taylorSeries (fun q : 𝕜 ↦ eulerFunction (q ^ k)) 0 =
      PowerSeries.expand k hk (pentagonalSeries 𝕜) := by
  rw [taylorSeries_comp_pow analyticAt_eulerFunction_zero k hk, taylorSeries_eulerFunction]

end TauCeti
