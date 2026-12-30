/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Hardy.Radial.LogProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Calculus.Hardy.Radial.Integral
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Exact quotients in Hardy's inequality

Let `ψ(t) = (1 - t²)²` for `|t| ≤ 1` and `ψ(t) = 0` otherwise. On a real inner product space of
dimension `n ≥ 1`, and for real `s` and `R > 0`, put

`u(x) = ‖x‖ ^ (-(n + s - 2) / 2) ψ(log ‖x‖ / R)`.

This is a `C¹` function supported in a compact subset of the complement of the origin. The two sides
of Hardy's inequality with exponent two can be evaluated on it, and their quotient is

`∫ u² ‖x‖ ^ (s - 2) / ∫ ‖Du‖² ‖x‖ ^ s = 4 R² / ((n + s - 2)² R² + 12)`.

* If `n + s ≠ 2`, the quotient is below the constant `(2 / (n + s - 2))²` of Hardy's inequality for
  every `R`, and tends to it as `R → ∞`. For `n = 3` and `s = 0` it is `4 R² / (R² + 12)`, which is
  `25 / 7` for `R = 10` and tends to `4`.
* If `n + s = 2`, the quotient is `R² / 3`, which is unbounded: there is no Hardy inequality at the
  critical exponent. This is the case `n = 3`, `s = -1`.

## Main results

* `TauCeti.Examples.RadialLogProfile.contDiff_testFunction`,
  `TauCeti.Examples.RadialLogProfile.hasCompactSupport_testFunction` and
  `TauCeti.Examples.RadialLogProfile.zero_notMem_tsupport_testFunction`: `u` is an admissible
  function in Hardy's inequality.
* `TauCeti.Examples.RadialLogProfile.lintegral_testFunction_sq_eq`: the quotient above.
* `TauCeti.Examples.RadialLogProfile.four_mul_sq_div_lt` and
  `TauCeti.Examples.RadialLogProfile.tendsto_four_mul_sq_div`: its comparison with the constant.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal

namespace TauCeti.Examples.RadialLogProfile

/-! ### The profile on the line -/

/-- The function `(1 - t²)²` on `[-1, 1]`, extended by zero. -/
def bump (t : ℝ) : ℝ := max (1 - t ^ 2) 0 ^ 2

theorem bump_def (t : ℝ) : bump t = max (1 - t ^ 2) 0 ^ 2 := (rfl)

theorem hasDerivAt_bump (t : ℝ) : HasDerivAt bump (-4 * t * max (1 - t ^ 2) 0) t := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  exact (h.max_zero_pow (n := 2) (by norm_num)).congr_deriv (by push_cast; ring)

theorem contDiff_bump : ContDiff ℝ 1 bump :=
  (contDiff_max_zero_pow (m := 1) (n := 2) one_lt_two).comp
    (contDiff_const.sub (contDiff_id.pow 2))

theorem hasCompactSupport_bump : HasCompactSupport bump :=
  .intro (isCompact_Icc (a := -1) (b := 1)) fun t ht ↦ by
    have : 1 - t ^ 2 ≤ 0 := by
      by_contra! h
      exact ht (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)))
    simp [bump_def, max_eq_right this]

/-- The integral over the line of `f(t) max(1 - t², 0) ^ k`, for `k ≠ 0`, is an integral over
`[-1, 1]`. -/
private theorem integral_mul_max_pow (f : ℝ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    ∫ t, f t * max (1 - t ^ 2) 0 ^ k = ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ k := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -1) (b := 1)]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [max_eq_left this]
  · intro t ht
    have : 0 < 1 - t ^ 2 := by
      by_contra! h
      simp [max_eq_right h, hk] at ht
    constructor <;> nlinarith

theorem integral_bump_sq : ∫ t, bump t ^ 2 = 256 / 315 := by
  have h := integral_mul_max_pow (fun _ ↦ 1) (k := 4) (by norm_num)
  simp only [one_mul] at h
  simp_rw [bump_def, ← pow_mul]
  rw [h]
  have h (t : ℝ) : (1 - t ^ 2) ^ 4 = 1 - 4 * t ^ 2 + 6 * t ^ 4 - 4 * t ^ 6 + t ^ 8 := by ring
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
    intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num

theorem integral_deriv_bump_sq : ∫ t, deriv bump t ^ 2 = 256 / 105 := by
  have h := integral_mul_max_pow (fun t ↦ 16 * t ^ 2) (k := 2) (by norm_num)
  have hd (t : ℝ) : deriv bump t ^ 2 = 16 * t ^ 2 * max (1 - t ^ 2) 0 ^ 2 := by
    rw [(hasDerivAt_bump t).deriv]
    ring
  simp_rw [hd]
  rw [h]
  have h (t : ℝ) : 16 * t ^ 2 * (1 - t ^ 2) ^ 2 = 16 * t ^ 2 - 32 * t ^ 4 + 16 * t ^ 6 := by ring
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only [h,
    intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-! ### The test functions -/

variable {E : Type*} [NormedAddCommGroup E] {R : ℝ}

/-- The radial function `‖x‖ ^ (-a) ψ(log ‖x‖ / R)`, where `ψ(t) = (1 - t²)²` on `[-1, 1]` and zero
elsewhere. -/
def testFunction (a R : ℝ) (x : E) : ℝ := radialLogProfile a (fun t ↦ bump (t / R)) ‖x‖

theorem testFunction_def (a R : ℝ) (x : E) :
    testFunction a R x = radialLogProfile a (fun t ↦ bump (t / R)) ‖x‖ := (rfl)

private theorem contDiff_bump_div (R : ℝ) : ContDiff ℝ 1 fun t ↦ bump (t / R) :=
  contDiff_bump.comp (contDiff_id.div_const R)

private theorem hasCompactSupport_bump_div (hR : R ≠ 0) :
    HasCompactSupport fun t ↦ bump (t / R) := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    hasCompactSupport_bump.comp_smul (inv_ne_zero hR)

theorem contDiff_testFunction [InnerProductSpace ℝ E] (a : ℝ) (hR : R ≠ 0) :
    ContDiff ℝ 1 (testFunction a R : E → ℝ) :=
  (contDiff_bump_div R).radialLogProfile_norm (hasCompactSupport_bump_div hR) a

theorem hasCompactSupport_testFunction [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : ℝ)
    (hR : R ≠ 0) : HasCompactSupport (testFunction a R : E → ℝ) :=
  have := FiniteDimensional.proper_real E
  ((hasCompactSupport_bump_div hR).radialLogProfile a).comp_norm

theorem zero_notMem_tsupport_testFunction (a : ℝ) (hR : R ≠ 0) :
    (0 : E) ∉ tsupport (testFunction a R) :=
  (hasCompactSupport_bump_div hR).zero_notMem_tsupport_radialLogProfile_norm a

/-! ### The quotients -/

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

/-- **The exact quotient in Hardy's inequality.** For the test function with exponent
`a = (n + s - 2) / 2`, the left-hand side of Hardy's inequality with exponent two is
`4 R² / ((n + s - 2)² R² + 12)` times the weighted Dirichlet integral. -/
theorem lintegral_testFunction_sq_eq (μ : Measure E) [μ.IsAddHaarMeasure] (s : ℝ) (hR : 0 < R) :
    ∫⁻ x : E, ‖testFunction ((finrank ℝ E + s - 2) / 2) R x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (‖x‖ ^ (s - 2)) ∂μ =
      ENNReal.ofReal (4 * R ^ 2 / ((finrank ℝ E + s - 2) ^ 2 * R ^ 2 + 12)) *
        ∫⁻ x : E, ‖fderiv ℝ (testFunction ((finrank ℝ E + s - 2) / 2) R) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  have hc := contDiff_bump_div R
  have hs := hasCompactSupport_bump_div hR.ne'
  have h2 : MemLp (fun t ↦ bump (t / R)) 2 := hc.continuous.memLp_of_hasCompactSupport hs
  have h2' : MemLp (deriv fun t ↦ bump (t / R)) 2 :=
    (hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport hs.deriv
  have hI : ∫ t, bump (t / R) ^ 2 = R * (256 / 315) := by
    rw [Measure.integral_comp_div (fun t ↦ bump t ^ 2) R, integral_bump_sq, abs_of_pos hR,
      smul_eq_mul]
  have hfun : (testFunction ((finrank ℝ E + s - 2) / 2) R : E → ℝ) =
      fun x ↦ radialLogProfile ((finrank ℝ E + s - 2) / 2) (fun t ↦ bump (t / R)) ‖x‖ :=
    funext (testFunction_def _ _)
  rw [hfun, lintegral_radialLogProfile_norm_sq_mul μ hc.continuous.measurable h2 (by ring),
    lintegral_fderiv_radialLogProfile_norm_sq_mul μ (hc.differentiable one_ne_zero) h2 h2'
      (by ring), integral_deriv_sq_comp_div bump hR, integral_deriv_bump_sq, hI, mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

/-- With `b = n + s - 2 ≠ 0`, every quotient is below the constant in Hardy's inequality. -/
theorem four_mul_sq_div_lt {b : ℝ} (hb : b ≠ 0) (R : ℝ) :
    4 * R ^ 2 / (b ^ 2 * R ^ 2 + 12) < (2 / |b|) ^ (2 : ℝ) := by
  rw [Real.rpow_two, div_pow, sq_abs, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- With `b = n + s - 2 ≠ 0`, the quotients tend to the constant in Hardy's inequality as
`R → ∞`. -/
theorem tendsto_four_mul_sq_div {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun R : ℝ ↦ 4 * R ^ 2 / (b ^ 2 * R ^ 2 + 12)) atTop (𝓝 ((2 / |b|) ^ (2 : ℝ))) := by
  have h0 : Tendsto (fun R : ℝ ↦ 12 / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h := (tendsto_const_nhds (x := (4 : ℝ))).div (h0.const_add (b ^ 2))
    (by simpa using hb)
  rw [Real.rpow_two, div_pow, sq_abs, show (2 : ℝ) ^ 2 / b ^ 2 = 4 / (b ^ 2 + 0) by norm_num]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp only [Pi.div_apply]
  field_simp

section Space

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- For `n = 3` and `s = 0` the quotient is `4 R² / (R² + 12)`. -/
theorem lintegral_testFunction_sq_div_norm_sq (hR : 0 < R) :
    ∫⁻ x : ℝ³, ‖testFunction (1 / 2) R x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (-2 : ℝ)) =
      ENNReal.ofReal (4 * R ^ 2 / (R ^ 2 + 12)) *
        ∫⁻ x : ℝ³, ‖fderiv ℝ (testFunction (1 / 2) R) x‖ₑ ^ (2 : ℝ) := by
  have h := lintegral_testFunction_sq_eq (volume : Measure ℝ³) 0 hR
  norm_num at h ⊢
  exact h

/-- For `n = 3`, `s = 0` and `R = 10` the quotient is `25 / 7`. -/
example :
    ∫⁻ x : ℝ³, ‖testFunction (1 / 2) 10 x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (-2 : ℝ)) =
      ENNReal.ofReal (25 / 7) * ∫⁻ x : ℝ³, ‖fderiv ℝ (testFunction (1 / 2) 10) x‖ₑ ^ (2 : ℝ) := by
  rw [lintegral_testFunction_sq_div_norm_sq (by norm_num)]
  norm_num

/-- For `n = 3` and `s = 0` the quotient tends to `4`, the constant in Hardy's inequality. -/
example : Tendsto (fun R : ℝ ↦ 4 * R ^ 2 / (R ^ 2 + 12)) atTop (𝓝 4) := by
  have h := tendsto_four_mul_sq_div one_ne_zero
  norm_num at h
  exact h

/-- For `n = 3` and the critical weight `s = -1` the quotient is `R² / 3`. -/
example (hR : 0 < R) :
    ∫⁻ x : ℝ³, ‖testFunction 0 R x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) =
      ENNReal.ofReal (R ^ 2 / 3) *
        ∫⁻ x : ℝ³, ‖fderiv ℝ (testFunction 0 R) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (‖x‖ ^ (-1 : ℝ)) := by
  have h := lintegral_testFunction_sq_eq (volume : Measure ℝ³) (-1) hR
  norm_num at h ⊢
  rw [h]
  congr 2
  ring

end Space

end TauCeti.Examples.RadialLogProfile
