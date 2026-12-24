/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Analytic.PowerSubstitution
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# The Taylor series of the Euler function

The pentagonal series gives the analytic expansion of the Euler function on the open unit ball,
allowing Euler products to be compared with formal power series over other coefficient rings.
Positive power substitution expands every exponent of this series by the same factor.

## Main results

* `TauCeti.eulerFunction_zero`, `TauCeti.eulerFunction_one`: the Euler function is one at zero, and
  zero at one, where its defining series diverges.
* `TauCeti.antitoneOn_eulerFunction`: the real Euler function is antitone on `[0, 1]`.
* `Nat.tendsto_qPochhammer_natCast_inv`, `TauCeti.monotoneOn_eulerFunction_natCast_inv`,
  `Nat.one_sub_inv_sub_inv_sq_le_eulerFunction_natCast_inv`,
  `TauCeti.eulerFunction_natCast_inv_pos`: for natural `q`, the real `eulerFunction q⁻¹` is the
  limit of `(q⁻¹; q⁻¹)_g`, monotone on `q ≥ 1`, at least `1 - q⁻¹ - q⁻²`, and positive for `q ≠ 1`.
* `TauCeti.eulerFunction_ne_zero`: the Euler function has no zero on the open unit ball.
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

/-- The real Euler function is antitone on `[0, 1]`. -/
theorem antitoneOn_eulerFunction : AntitoneOn (eulerFunction : ℝ → ℝ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.2.eq_or_lt with rfl | hx₁
  · rw [hy.2.antisymm hxy]
  have hx' : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx.1]
  rcases hy.2.eq_or_lt with rfl | hy₁
  · rw [eulerFunction_one, eulerFunction_eq_tprod hx']
    exact tprod_nonneg fun i ↦ sub_nonneg.2 (pow_le_one₀ hx.1 hx.2)
  have hy' : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy.1]
  exact le_of_tendsto_of_tendsto' (hasProd_eulerFunction hy').tendsto_prod_nat
    (hasProd_eulerFunction hx').tendsto_prod_nat fun n ↦
      Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (pow_le_one₀ hy.1 hy.2)) fun i _ ↦
        sub_le_sub_left (pow_le_pow_left₀ hx.1 hxy _) _

/-- For every natural number `q`, the finite products `(q⁻¹; q⁻¹)_g = ∏_{j=1}^{g} (1 - q⁻ʲ)` tend
to `eulerFunction q⁻¹` as `g → ∞`. -/
theorem _root_.Nat.tendsto_qPochhammer_natCast_inv (q : ℕ) :
    Filter.Tendsto (qPochhammer (q : ℝ)⁻¹ (q : ℝ)⁻¹) .atTop (nhds (eulerFunction (q : ℝ)⁻¹)) := by
  rcases lt_trichotomy q 1 with h | rfl | h
  · have : q = 0 := by omega
    simp [this, funext (qPochhammer_zero_left (0 : ℝ))]
  · rw [Nat.cast_one, inv_one, eulerFunction_one]
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    simp
  · have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) h
    simpa only [eulerFunction_eq_tprod hq, pow_succ'] using tendsto_qPochhammer_atTop hq (q : ℝ)⁻¹

/-- `eulerFunction q⁻¹` is nondecreasing in the natural number `q ≥ 1`. -/
theorem monotoneOn_eulerFunction_natCast_inv :
    MonotoneOn (fun q : ℕ ↦ eulerFunction (q : ℝ)⁻¹) (Set.Ici 1) := by
  intro q hq r _ hqr
  have hq₀ : 0 < q := one_pos.trans_le (Set.mem_Ici.mp hq)
  exact antitoneOn_eulerFunction ⟨by positivity, Nat.cast_inv_le_one r⟩
    ⟨by positivity, Nat.cast_inv_le_one q⟩ (inv_anti₀ (by positivity) (Nat.cast_le.mpr hqr))

/-- For every natural number `q`, `eulerFunction q⁻¹ ≥ 1 - q⁻¹ - q⁻²`, which is `1/4` at two and
`5/9` at three. -/
theorem _root_.Nat.one_sub_inv_sub_inv_sq_le_eulerFunction_natCast_inv (q : ℕ) :
    1 - (q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2 ≤ eulerFunction (q : ℝ)⁻¹ := by
  by_cases h : q = 1
  · norm_num [h]
  have hx := Nat.cast_inv_lt_one (α := ℝ) h
  have hle := one_sub_mul_one_sub_div_le_tprod_one_sub_mul_pow hx.le (by positivity) hx
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (sub_pos.mpr hx).ne', ← sq] at hle
  rw [eulerFunction_eq_tprod (by rwa [Real.norm_of_nonneg (by positivity)])]
  simpa only [pow_succ'] using hle

/-- `eulerFunction q⁻¹` is positive for every natural number `q ≠ 1`. -/
theorem eulerFunction_natCast_inv_pos {q : ℕ} (h : q ≠ 1) : 0 < eulerFunction (q : ℝ)⁻¹ := by
  have hx := Nat.cast_inv_lt_one (α := ℝ) h
  rw [eulerFunction_eq_tprod (by rwa [Real.norm_of_nonneg (by positivity)])]
  simpa only [pow_succ'] using tprod_one_sub_mul_pow_pos hx (by positivity) hx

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
