/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The logarithmic factor and the standard functions of singularity analysis

The standard scale of singularity analysis is the family of functions
`(1 - z) ^ (-α) * λ(z) ^ β`, where `λ(z) = z⁻¹ log (1 / (1 - z))` is the logarithmic factor
(Flajolet–Sedgewick, (29) of Chapter VI). The transfer theorems compare a generating function with
finitely many members of this family near its dominant singularities, and read off the asymptotics
of its coefficients from the coefficients of those members.

This file defines `λ`, with its removable value `λ(0) = 1`, the functions of the standard scale and
their Taylor coefficients, and proves the properties of `λ` that the standard scale needs:
* `λ` is holomorphic on `{z | 1 - z ∈ slitPlane}`, the plane slit along `[1, ∞)`;
* `λ(z) = ∫₀¹ (1 - t z)⁻¹ dt` there, so that `λ` has positive real part on the half-plane
  `re z < 1`, in particular on the closed unit disc minus `1`;
* `λ(z) = ∑ zⁿ / (n + 1)` on the open unit disc;
* `λ` has positive real part on the slit disc `{‖z‖ < R, 1 - z ∈ slitPlane}` for some `R > 1`:
  near `1` the factor `-log (1 - z)` is large with bounded imaginary part.

Consequently every function `(1 - z) ^ (-α) * λ(z) ^ β` of the standard scale is holomorphic on the
open unit disc and on the Δ-domains `Δ(φ, R)` for `0 ≤ φ` and this `R > 1`, and its Taylor
coefficients at `0` are the coefficients of any power series that represents it near `0`.

## Main definitions

* `TauCeti.logFactor`: the logarithmic factor `λ`.
* `TauCeti.standardFn α β`: the function `(1 - z) ^ (-α) * λ(z) ^ β`.
* `TauCeti.standardCoeff α β n`: its `n`-th Taylor coefficient at `0`.

## Main results

* `TauCeti.differentiableOn_logFactor`, `TauCeti.re_logFactor_pos`, `TauCeti.hasSum_logFactor`
  and their conjunction `TauCeti.logFactor_basic`.
* `TauCeti.logFactor_eq_integral`: the integral representation of `λ`.
* `TauCeti.exists_one_lt_re_logFactor_pos`: positivity of the real part beyond the unit circle.
* `TauCeti.differentiableOn_standardFn_ball`,
  `TauCeti.exists_one_lt_differentiableOn_standardFn_deltaDomain`: holomorphy of the standard
  functions on the unit disc and on Δ-domains.
* `TauCeti.hasSum_standardCoeff_mul_pow`: every standard function is the sum of its Taylor series
  on the open unit disc.
* `TauCeti.standardCoeff_eq_of_hasSum`: the Taylor coefficients of `standardFn α β` are the
  coefficients of any power series representing it on a disc about `0`; for instance
  `standardCoeff α 0 n = Ring.choose (α + n - 1) n` and `standardCoeff 0 1 n = 1 / (n + 1)`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, §VI.2, (29), p. 393.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  §3.4, p. 71.
-/

public section

open Complex Metric Set
open scoped Real

namespace TauCeti

/-- The logarithmic factor `λ(z) = z⁻¹ log (1 / (1 - z)) = -log (1 - z) / z` of singularity
analysis, with its removable value `λ(0) = 1` (Flajolet–Sedgewick, (29) of Chapter VI). It is
holomorphic off the ray `[1, ∞)` (`TauCeti.differentiableOn_logFactor`). -/
noncomputable def logFactor (z : ℂ) : ℂ :=
  if z = 0 then 1 else -log (1 - z) / z

/-- The functions `(1 - z) ^ (-α) * λ(z) ^ β` of the standard scale of singularity analysis, with
principal complex powers. -/
noncomputable def standardFn (α β z : ℂ) : ℂ :=
  (1 - z) ^ (-α) * logFactor z ^ β

/-- The Taylor coefficients `iteratedDeriv n (standardFn α β) 0 / n!` of the standard function
`(1 - z) ^ (-α) * λ(z) ^ β` at `0`. -/
noncomputable def standardCoeff (α β : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (standardFn α β) 0 / n.factorial

variable {z : ℂ}

/-! ### The logarithmic factor -/

@[simp]
theorem logFactor_zero : logFactor 0 = 1 := by
  simp [logFactor]

theorem logFactor_of_ne_zero (hz : z ≠ 0) : logFactor z = -log (1 - z) / z := by
  simp [logFactor, hz]

/-- `λ` is the difference quotient of `-log (1 - z)` at `0`; this exhibits `λ(0) = 1` as the
removable value. -/
theorem logFactor_eq_dslope : logFactor = dslope (fun z ↦ -log (1 - z)) 0 := by
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · have h : HasDerivAt (fun z ↦ -log (1 - z)) 1 0 := by
      convert (((hasDerivAt_id (0 : ℂ)).const_sub 1).clog (by simp)).neg using 1
      · ext; simp
      · simp
    rw [dslope_same, h.deriv, logFactor_zero]
  · rw [logFactor_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field]
    simp

/-- `λ` is holomorphic off the ray `[1, ∞)`. -/
theorem differentiableOn_logFactor : DifferentiableOn ℂ logFactor {z | 1 - z ∈ slitPlane} := by
  rw [logFactor_eq_dslope, differentiableOn_dslope
    (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds (by simp))]
  exact fun z hz ↦ ((differentiableAt_id.const_sub 1).clog hz).neg.differentiableWithinAt

/-- The Taylor series `λ(z) = ∑ zⁿ / (n + 1)` on the open unit disc. -/
theorem hasSum_logFactor (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (n + 1)) (logFactor z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [logFactor_zero]
    convert hasSum_ite_eq 0 (1 : ℂ) using 2 with n
    rcases eq_or_ne n 0 with rfl | hn <;> simp_all
  · rw [logFactor_of_ne_zero hz0]
    convert (hasSum_taylorSeries_neg_log' hz).div_const z using 2 with n
    rw [pow_succ]
    field_simp

/-- The integral representation `λ(z) = ∫₀¹ (1 - t z)⁻¹ dt` off the ray `[1, ∞)`. -/
theorem logFactor_eq_integral (hz : 1 - z ∈ slitPlane) :
    logFactor z = ∫ t : ℝ in 0..1, (1 - t * z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rw [logFactor_of_ne_zero hz0, ← log_inv _ (slitPlane_arg_ne_pi hz), log_inv_eq_integral hz,
      mul_div_cancel_left₀ _ hz0]
    simp only [real_smul]

/-- On the half-plane `re z < 1`, `λ` has positive real part. -/
theorem re_logFactor_pos_of_re_lt_one (hz : z.re < 1) : 0 < (logFactor z).re := by
  have hre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t * z).re := by
    have : t * z.re < 1 := by
      rcases le_or_gt z.re 0 with h | h
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    simpa using this
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t * z)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht h ↦ by simpa [h] using hre t ht
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  rw [logFactor_eq_integral (mem_slitPlane_iff.2 (Or.inl (by simpa using hz))),
    ← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hint]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((RCLike.continuous_re.comp_continuousOn hcont).intervalIntegrable) (fun t ht ↦ ?_) zero_lt_one
  rw [RCLike.re_eq_complex_re, inv_re]
  exact div_pos (hre t (Ioo_subset_Icc_self ht))
    (normSq_pos.2 fun h ↦ by simpa [h] using hre t (Ioo_subset_Icc_self ht))

/-- On the closed unit disc minus `1`, `λ` has positive real part. -/
theorem re_logFactor_pos (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : 0 < (logFactor z).re :=
  re_logFactor_pos_of_re_lt_one (by simpa using re_one_sub_pos hz hz1)

/-- **The logarithmic factor.** `λ` is holomorphic off the ray `[1, ∞)`, has positive real part on
the closed unit disc minus `1`, and has the Taylor series `∑ zⁿ / (n + 1)` on the open unit disc
(Flajolet–Sedgewick, (29) of Chapter VI). -/
theorem logFactor_basic :
    DifferentiableOn ℂ logFactor {z | 1 - z ∈ slitPlane} ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → 0 < (logFactor z).re) ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n / (n + 1 : ℂ)) (logFactor z) :=
  ⟨differentiableOn_logFactor, fun _ ↦ re_logFactor_pos,
    fun _ hz ↦ hasSum_logFactor (mem_ball_zero_iff.1 hz)⟩

/-- Near `1`, off the ray `[1, ∞)`, `λ` has positive real part: writing `w = 1 - z`, the real part
`-log ‖w‖` of `-log w` dominates its imaginary part `-arg w`, which is at most `π`. -/
private theorem re_logFactor_pos_of_norm_one_sub_le (hz : 1 - z ∈ slitPlane)
    (hz6 : ‖1 - z‖ ≤ 1 / 6) : 0 < (logFactor z).re := by
  have hw : 0 < ‖1 - z‖ := norm_pos_iff.2 (slitPlane_ne_zero hz)
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz6
  have hL : 1 - ‖1 - z‖ ≤ -Real.log ‖1 - z‖ := by linarith [Real.log_le_sub_one_of_pos hw]
  have hre : 1 - ‖1 - z‖ ≤ z.re := by linarith [re_le_norm (1 - z), sub_re 1 z, one_re]
  have him : |(arg (1 - z)) * z.im| ≤ π * ‖1 - z‖ := by
    rw [abs_mul]
    refine mul_le_mul (abs_arg_le_pi _) ?_ (abs_nonneg _) Real.pi_pos.le
    simpa using abs_im_le_norm (1 - z)
  rw [logFactor_of_ne_zero hz0, div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hz0)
  simp only [neg_re, neg_im, log_re, log_im]
  -- `-log ‖1 - z‖ * re z ≥ (1 - ‖1 - z‖) ^ 2 ≥ (5 / 6) ^ 2 > 4 / 6 ≥ π * ‖1 - z‖ ≥ |arg * im|`
  have hprod : (1 - ‖1 - z‖) ^ 2 ≤ -Real.log ‖1 - z‖ * z.re := by
    rw [sq]
    exact mul_le_mul hL hre (by linarith) (by linarith)
  have hpi : π * ‖1 - z‖ < (1 - ‖1 - z‖) ^ 2 := calc
    π * ‖1 - z‖ ≤ 4 * (1 / 6) := mul_le_mul Real.pi_le_four hz6 hw.le (by norm_num)
    _ < (1 - 1 / 6) ^ 2 := by norm_num
    _ ≤ (1 - ‖1 - z‖) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith [abs_le.1 him]

/-- **Positivity of `re λ` beyond the unit circle.** There is `R > 1` such that `λ` has positive
real part on the slit disc `{z | ‖z‖ < R, 1 - z ∈ slitPlane}`, which contains the closed unit
disc minus `1` and the Δ-domains `Δ(φ, R)` for `0 ≤ φ`. -/
theorem exists_one_lt_re_logFactor_pos :
    ∃ R, 1 < R ∧ ∀ z : ℂ, ‖z‖ < R → 1 - z ∈ slitPlane → 0 < (logFactor z).re := by
  refine ⟨1 + 1 / 100, by norm_num, fun z hzR hz ↦ ?_⟩
  rcases lt_or_ge z.re 1 with h | h
  · exact re_logFactor_pos_of_re_lt_one h
  refine re_logFactor_pos_of_norm_one_sub_le hz ?_
  -- `‖1 - z‖ ^ 2 = 1 - 2 re z + ‖z‖ ^ 2 ≤ 1 - 2 + (1 + 1 / 100) ^ 2 ≤ (1 / 6) ^ 2`
  have hsq : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, sub_re, sub_im, one_re,
      one_im]
    ring
  have hzR2 : ‖z‖ ^ 2 ≤ (1 + 1 / 100) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzR.le 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
  linarith

/-! ### The standard functions -/

variable {α β : ℂ}

theorem standardFn_apply : standardFn α β z = (1 - z) ^ (-α) * logFactor z ^ β :=
  (rfl)

theorem standardCoeff_def (n : ℕ) :
    standardCoeff α β n = iteratedDeriv n (standardFn α β) 0 / n.factorial :=
  (rfl)

@[simp]
theorem standardFn_zero_right : standardFn α 0 z = (1 - z) ^ (-α) := by
  simp [standardFn_apply]

@[simp]
theorem standardFn_zero_one : standardFn 0 1 = logFactor := by
  ext z
  simp [standardFn_apply]

/-- The standard function `(1 - z) ^ (-α) * λ(z) ^ β` is holomorphic wherever both `1 - z` and
`λ(z)` lie in the slit plane. -/
theorem differentiableOn_standardFn (α β : ℂ) :
    DifferentiableOn ℂ (standardFn α β) {z | 1 - z ∈ slitPlane ∧ logFactor z ∈ slitPlane} := by
  have hl : DifferentiableOn ℂ logFactor {z | 1 - z ∈ slitPlane ∧ logFactor z ∈ slitPlane} :=
    differentiableOn_logFactor.mono fun _ h ↦ h.1
  exact fun z hz ↦
    ((differentiableWithinAt_id.const_sub 1).cpow (differentiableWithinAt_const _) hz.1).mul
      ((hl z hz).cpow (differentiableWithinAt_const _) hz.2)

/-- The standard functions are holomorphic on the open unit disc. -/
theorem differentiableOn_standardFn_ball (α β : ℂ) :
    DifferentiableOn ℂ (standardFn α β) (ball 0 1) :=
  (differentiableOn_standardFn α β).mono fun z hz ↦ by
    have hz : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    exact ⟨one_sub_mem_slitPlane_of_norm_lt_one hz, mem_slitPlane_iff.2 <| Or.inl <|
      re_logFactor_pos hz.le fun h ↦ by simp [h] at hz⟩

/-- **The standard functions on Δ-domains.** There is `R > 1` such that every standard function
`(1 - z) ^ (-α) * λ(z) ^ β` is holomorphic on the Δ-domain `Δ(φ, R)` for every `φ ≥ 0`. -/
theorem exists_one_lt_differentiableOn_standardFn_deltaDomain :
    ∃ R, 1 < R ∧ ∀ (α β : ℂ) {φ : ℝ}, 0 ≤ φ →
      DifferentiableOn ℂ (standardFn α β) (deltaDomain φ R) := by
  obtain ⟨R, hR, hpos⟩ := exists_one_lt_re_logFactor_pos
  refine ⟨R, hR, fun α β φ hφ ↦ (differentiableOn_standardFn α β).mono fun z hz ↦ ?_⟩
  have hz' := one_sub_mem_slitPlane_of_mem_deltaDomain hφ hz
  exact ⟨hz', mem_slitPlane_iff.2 (Or.inl (hpos z (mem_deltaDomain.1 hz).1 hz'))⟩

/-! ### The Taylor coefficients of the standard functions -/

/-- **Taylor series of the standard functions.** On the open unit disc, the standard function
`(1 - z) ^ (-α) * λ(z) ^ β` is the sum of its Taylor series `∑ standardCoeff α β n * zⁿ`. -/
theorem hasSum_standardCoeff_mul_pow (α β : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ standardCoeff α β n * z ^ n) (standardFn α β z) := by
  convert Complex.hasSum_taylorSeries_on_ball (differentiableOn_standardFn_ball α β) hz
    using 2 with n
  rw [standardCoeff_def, smul_eq_mul, smul_eq_mul, sub_zero]
  ring

/-- The Taylor coefficients of a standard function are the coefficients of any power series
representing it on a disc about `0`. -/
theorem standardCoeff_eq_of_hasSum {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n ↦ a n * z ^ n) (standardFn α β z)) (n : ℕ) :
    standardCoeff α β n = a n :=
  congrFun (eq_of_forall_norm_lt_hasSum_mul_pow (lt_min hr one_pos)
    (fun _ hz ↦ hasSum_standardCoeff_mul_pow α β
      (mem_ball_zero_iff.2 (hz.trans_le (min_le_right _ _))))
    fun z hz ↦ ha z (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))) n

/-- Without logarithmic factor, the Taylor coefficients of `(1 - z) ^ (-α)` are the generalized
binomial coefficients `Ring.choose (α + n - 1) n`. -/
@[simp]
theorem standardCoeff_zero_right (α : ℂ) (n : ℕ) :
    standardCoeff α 0 n = Ring.choose (α + n - 1) n := by
  refine standardCoeff_eq_of_hasSum (a := fun m : ℕ ↦ Ring.choose (α + m - 1) m) one_pos
    (fun z hz ↦ ?_) n
  rw [standardFn_zero_right]
  simpa only [Ring.multichoose_eq] using
    hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := α) (mem_ball_zero_iff.1 hz)

/-- The Taylor coefficients of `λ` are `1 / (n + 1)`. -/
@[simp]
theorem standardCoeff_zero_one (n : ℕ) : standardCoeff 0 1 n = 1 / (n + 1) := by
  refine standardCoeff_eq_of_hasSum (a := fun n : ℕ ↦ 1 / (n + 1 : ℂ)) one_pos (fun z hz ↦ ?_) n
  simpa [div_eq_inv_mul] using hasSum_logFactor (mem_ball_zero_iff.1 hz)

end TauCeti
