/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul

/-!
# Tychonoff's profile and the convergence of Tychonoff's series

Tychonoff's example of a nonzero solution of the heat equation `∂ₜu = ∂ₓ²u` on the line with
zero initial values is the series

`u(t, x) = ∑ₖ φ⁽ᵏ⁾(t) x²ᵏ / (2k)!`,

built from the profile `φ(t) = exp (-1 / t²)` for `t > 0`, extended by `0` for `t ≤ 0`
(`TauCeti.PDE.tychonoffProfile`; Mathlib's `expNegInvGlue` is the different function
`exp (-1 / t)`). Formally the `(k + 1)`-st term of `∂ₓ²u` is the `k`-th term of `∂ₜu`, so
`u` solves the heat equation once the series may be differentiated termwise. This file proves
the analytic input of that argument: `φ` is smooth on `ℝ` with all derivatives `0` on `(-∞, 0]`,
and its derivatives obey the Gevrey bound

`|φ⁽ᵏ⁾(t)| ≤ k! (2 / t)ᵏ exp (-2 / (9 t²))` for `t > 0`, hence `|φ⁽ᵏ⁾(t)| ≤ k! √(9k / e)ᵏ`.

The second bound makes the series converge absolutely at every point `(t, x)`; its sum
`TauCeti.PDE.tychonoffSolution` vanishes for `t ≤ 0` and equals `φ(t)` at `x = 0`.

## The argument

For `t > 0` the profile is the restriction of `ζ ↦ exp (-ζ⁻²)`, holomorphic on `ℂ \ {0}`. On the
circle `|ζ - t| = t / 2` one has `Re ζ⁻² ≥ 2 / (9 t²)`, so Cauchy's estimate
(`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) gives the first bound for the
complex derivatives. Their real parts are the derivatives of the profile on `(0, ∞)`
(`HasDerivAt.real_of_complex`). The first bound gives `|φ⁽ᵏ⁾(t)| ≤ C t²` near `0`, so each
derivative, extended by `0` to `t ≤ 0`, is differentiable at `0` with derivative `0`; by induction
these extensions are the iterated derivatives of `φ`. Maximizing `σᵏ exp (-2σ² / 9)` over
`σ = 1 / t > 0` (`TauCeti.isGreatest_rpow_mul_exp_neg_mul_sq`) gives the uniform bound, and with
`(2k)! ≥ k! (k + 1)ᵏ` the terms of the series are eventually smaller than `2⁻ᵏ`.

## Main declarations

All declarations are in the `TauCeti.PDE` namespace.

* `tychonoffProfile`: the profile `exp (-1 / t²)`, extended by `0` to `t ≤ 0`.
* `contDiff_tychonoffProfile`: it is smooth on `ℝ`.
* `iteratedDeriv_tychonoffProfile_of_nonpos`: its derivatives vanish on `(-∞, 0]`.
* `abs_iteratedDeriv_tychonoffProfile_le_of_pos`, `abs_iteratedDeriv_tychonoffProfile_le`: the
  pointwise and the uniform Gevrey bound.
* `tychonoffSolution`, `summable_tychonoffSolution`, `hasSum_tychonoffSolution`: Tychonoff's
  series and its convergence.
* `tychonoffSolution_of_nonpos`, `tychonoffSolution_apply_zero`: it vanishes for `t ≤ 0`, and at
  `x = 0` it is the profile, positive for `t > 0`.

## References

* A. Tychonoff, *Théorèmes d'unicité pour l'équation de la chaleur*, Mat. Sb. 42 (1935),
  199–216.
* S. Angenent, *The Tychonov solution*, lecture notes for Math 819, University of Wisconsin,
  2016, equations (1)–(3).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Complex Filter Metric Asymptotics
open scoped Nat Topology ContDiff

/-- **Tychonoff's profile** `φ(t) = exp (-1 / t²)` for `t > 0`, extended by `0` for `t ≤ 0`. It is
smooth (`TauCeti.PDE.contDiff_tychonoffProfile`) and flat at `0`. -/
def tychonoffProfile (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(t ^ 2)⁻¹) else 0

variable {t : ℝ}

theorem tychonoffProfile_of_pos (ht : 0 < t) : tychonoffProfile t = Real.exp (-(t ^ 2)⁻¹) :=
  ite_eq_left ht

theorem tychonoffProfile_of_nonpos (ht : t ≤ 0) : tychonoffProfile t = 0 :=
  ite_eq_right ht.not_gt

theorem tychonoffProfile_pos (ht : 0 < t) : 0 < tychonoffProfile t := by
  rw [tychonoffProfile_of_pos ht]
  exact Real.exp_pos _

theorem tychonoffProfile_nonneg (t : ℝ) : 0 ≤ tychonoffProfile t := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (tychonoffProfile_pos ht).le
  · exact (tychonoffProfile_of_nonpos ht).ge

/-! ### The holomorphic extension and Cauchy's estimate -/

/-- The holomorphic extension `ζ ↦ exp (-ζ⁻²)` of the profile to `ℂ \ {0}`. -/
private def complexProfile (ζ : ℂ) : ℂ :=
  cexp (-(ζ ^ 2)⁻¹)

private theorem differentiableOn_complexProfile : DifferentiableOn ℂ complexProfile {0}ᶜ := by
  intro ζ hζ
  have hζ : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ
  unfold complexProfile
  fun_prop (disch := exact hζ)

private theorem analyticOnNhd_iteratedDeriv_complexProfile (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k complexProfile) {0}ᶜ := by
  rw [iteratedDeriv_eq_iterate]
  exact (differentiableOn_complexProfile.analyticOnNhd isOpen_compl_singleton).iterated_deriv k

/-- On the circle `|ζ - t| = t / 2`, `Re ζ⁻² ≥ 2 / (9 t²)`. -/
private theorem div_le_re_inv_sq (ht : 0 < t) {ζ : ℂ} (hζ : ζ ∈ sphere (t : ℂ) (t / 2)) :
    2 / (9 * t ^ 2) ≤ ((ζ ^ 2)⁻¹).re := by
  have hd : (ζ.re - t) ^ 2 + ζ.im ^ 2 = (t / 2) ^ 2 := by
    have h := Complex.sq_norm (ζ - t)
    rw [mem_sphere_iff_norm.1 hζ, Complex.normSq_apply] at h
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h
    linarith
  have him : ζ.im * ζ.im = (t / 2) ^ 2 - (ζ.re - t) ^ 2 := by linarith
  have hre : t / 2 ≤ ζ.re := by nlinarith [sq_nonneg ζ.im]
  have hn : 0 < ζ.re * ζ.re + ((t / 2) ^ 2 - (ζ.re - t) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hre ht.le]
  rw [inv_re, map_pow, Complex.normSq_apply, sq ζ, mul_re, him,
    div_le_div_iff₀ (by positivity) (pow_pos hn 2)]
  -- With `a = Re ζ`, the difference of the two sides is `t² (10 (a - 3t/5)² + 81 t² / 40)`.
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (ζ.re - 3 * t / 5)), pow_pos ht 4]

private theorem norm_complexProfile_le (ht : 0 < t) {ζ : ℂ} (hζ : ζ ∈ sphere (t : ℂ) (t / 2)) :
    ‖complexProfile ζ‖ ≤ Real.exp (-(2 / (9 * t ^ 2))) := by
  rw [complexProfile, norm_exp, neg_re]
  exact Real.exp_le_exp.2 (neg_le_neg (div_le_re_inv_sq ht hζ))

private theorem norm_iteratedDeriv_complexProfile_le (k : ℕ) (ht : 0 < t) :
    ‖iteratedDeriv k complexProfile t‖ ≤
      k ! * Real.exp (-(2 / (9 * t ^ 2))) / (t / 2) ^ k := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity) ?_
    fun ζ hζ ↦ norm_complexProfile_le ht hζ
  refine (differentiableOn_complexProfile.mono ?_).diffContOnCl
  rw [closure_ball _ (by positivity : t / 2 ≠ 0)]
  rintro ζ hζ rfl
  rw [mem_closedBall, dist_zero_left, norm_real, Real.norm_of_nonneg ht.le] at hζ
  linarith

/-! ### The derivatives of the profile -/

/-- The candidate for `φ⁽ᵏ⁾`: the real part of the `k`-th complex derivative for `t > 0`, and `0`
for `t ≤ 0`. The holomorphic extension does not reach `t = 0`, so identifying these with the real
derivatives of the profile takes an induction through `0`, not only
`DifferentiableOn.iteratedDeriv_ofReal`. -/
private def profileDeriv (k : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then (iteratedDeriv k complexProfile t).re else 0

private theorem profileDeriv_of_pos (k : ℕ) (ht : 0 < t) :
    profileDeriv k t = (iteratedDeriv k complexProfile t).re :=
  ite_eq_left ht

private theorem profileDeriv_of_nonpos (k : ℕ) (ht : t ≤ 0) : profileDeriv k t = 0 :=
  ite_eq_right ht.not_gt

private theorem profileDeriv_zero : profileDeriv 0 = tychonoffProfile := by
  ext t
  unfold profileDeriv tychonoffProfile
  split_ifs
  · rw [iteratedDeriv_zero, complexProfile,
      show -((t : ℂ) ^ 2)⁻¹ = ((-(t ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring, exp_ofReal_re]
  · rfl

private theorem abs_profileDeriv_le (k : ℕ) (ht : 0 < t) :
    |profileDeriv k t| ≤ k ! * (2 / t) ^ k * Real.exp (-(2 / (9 * t ^ 2))) := by
  rw [profileDeriv_of_pos k ht]
  refine (abs_re_le_norm _).trans ((norm_iteratedDeriv_complexProfile_le k ht).trans_eq ?_)
  rw [div_pow, div_pow]
  field_simp

/-- `σᵏ exp (-2σ² / 9) ≤ √(9k / (4e))ᵏ` for `σ ≥ 0`, the maximum over `σ ≥ 0`. -/
private theorem pow_mul_exp_neg_le (k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    σ ^ k * Real.exp (-(2 / 9 * σ ^ 2)) ≤ √(9 * k / (4 * Real.exp 1)) ^ k := by
  have h := (isGreatest_rpow_mul_exp_neg_mul_sq (a := 2 / 9) (r := k) (by norm_num)
    k.cast_nonneg).2 ⟨σ, hσ, rfl⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast σ]
  convert h using 2 <;> ring

/-- The pointwise bound in terms of `σ = 1 / t`. -/
private theorem abs_profileDeriv_le_mul_pow (k j : ℕ) (ht : 0 < t) :
    |profileDeriv k t| ≤ k ! * 2 ^ k * √(9 * (k + j : ℕ) / (4 * Real.exp 1)) ^ (k + j) *
      t ^ j := by
  have hσ : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  have h := pow_mul_exp_neg_le (k + j) hσ
  have hexp : -(2 / (9 * t ^ 2)) = -(2 / 9 * t⁻¹ ^ 2) := by field_simp
  have heq : (2 / t) ^ k * Real.exp (-(2 / (9 * t ^ 2))) =
      2 ^ k * (t⁻¹ ^ (k + j) * Real.exp (-(2 / 9 * t⁻¹ ^ 2))) * t ^ j := by
    rw [hexp]
    simp only [div_pow, inv_pow, pow_add]
    field_simp
  calc |profileDeriv k t| ≤ k ! * ((2 / t) ^ k * Real.exp (-(2 / (9 * t ^ 2)))) := by
        rw [← mul_assoc]; exact abs_profileDeriv_le k ht
    _ ≤ _ := by
      rw [heq, ← mul_assoc, ← mul_assoc]
      gcongr

/-- Each candidate derivative is `O(t²)` at `0`. -/
private theorem exists_abs_profileDeriv_le_mul_sq (k : ℕ) :
    ∃ C, ∀ t, |profileDeriv k t| ≤ C * t ^ 2 := by
  refine ⟨k ! * 2 ^ k * √(9 * (k + 2 : ℕ) / (4 * Real.exp 1)) ^ (k + 2), fun t ↦ ?_⟩
  rcases lt_or_ge 0 t with ht | ht
  · exact abs_profileDeriv_le_mul_pow k 2 ht
  · rw [profileDeriv_of_nonpos k ht, abs_zero]
    positivity

private theorem hasDerivAt_profileDeriv (k : ℕ) (t : ℝ) :
    HasDerivAt (profileDeriv k) (profileDeriv (k + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [profileDeriv_of_nonpos _ ht.le]
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    rw [profileDeriv_of_nonpos _ hs.le]
  · -- At `0` the candidate is `O(t²)`, so its derivative there is `0`.
    obtain ⟨C, hC⟩ := exists_abs_profileDeriv_le_mul_sq k
    rw [profileDeriv_of_nonpos _ le_rfl, hasDerivAt_iff_isLittleO_nhds_zero,
      profileDeriv_of_nonpos _ le_rfl]
    simp only [zero_add, smul_zero, sub_zero]
    refine IsBigO.trans_isLittleO (IsBigO.of_bound C (Eventually.of_forall fun s ↦ ?_))
      (isLittleO_pow_id one_lt_two)
    rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, sq_abs]
    exact hC s
  · have hd : HasDerivAt (iteratedDeriv k complexProfile)
        (iteratedDeriv (k + 1) complexProfile t) t := by
      rw [iteratedDeriv_succ]
      exact (analyticOnNhd_iteratedDeriv_complexProfile k t
        (ofReal_ne_zero.2 ht.ne')).differentiableAt.hasDerivAt
    rw [profileDeriv_of_pos _ ht]
    refine hd.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [profileDeriv_of_pos _ hs]

private theorem iteratedDeriv_tychonoffProfile_eq (k : ℕ) :
    iteratedDeriv k tychonoffProfile = profileDeriv k := by
  induction k with
  | zero => rw [iteratedDeriv_zero, profileDeriv_zero]
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih, (hasDerivAt_profileDeriv k t).deriv]

/-! ### Smoothness and the Gevrey bounds -/

/-- The `k`-th derivative of Tychonoff's profile has derivative the `(k + 1)`-st at every point,
including `0`. -/
theorem hasDerivAt_iteratedDeriv_tychonoffProfile (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k tychonoffProfile)
      (iteratedDeriv (k + 1) tychonoffProfile t) t := by
  rw [iteratedDeriv_tychonoffProfile_eq, iteratedDeriv_tychonoffProfile_eq]
  exact hasDerivAt_profileDeriv k t

/-- Tychonoff's profile is smooth on `ℝ`. -/
theorem contDiff_tychonoffProfile : ContDiff ℝ ∞ tychonoffProfile :=
  contDiff_of_differentiable_iteratedDeriv fun k _ t ↦
    (hasDerivAt_iteratedDeriv_tychonoffProfile k t).differentiableAt

/-- All derivatives of Tychonoff's profile vanish on `(-∞, 0]`. -/
theorem iteratedDeriv_tychonoffProfile_of_nonpos (k : ℕ) (ht : t ≤ 0) :
    iteratedDeriv k tychonoffProfile t = 0 := by
  rw [iteratedDeriv_tychonoffProfile_eq, profileDeriv_of_nonpos k ht]

/-- **The Gevrey bound of Tychonoff's profile at `t > 0`**:
`|φ⁽ᵏ⁾(t)| ≤ k! (2 / t)ᵏ exp (-2 / (9 t²))`. -/
theorem abs_iteratedDeriv_tychonoffProfile_le_of_pos (k : ℕ) (ht : 0 < t) :
    |iteratedDeriv k tychonoffProfile t| ≤ k ! * (2 / t) ^ k * Real.exp (-2 / (9 * t ^ 2)) := by
  rw [iteratedDeriv_tychonoffProfile_eq, neg_div]
  exact abs_profileDeriv_le k ht

/-- **The uniform Gevrey bound of Tychonoff's profile**: `|φ⁽ᵏ⁾(t)| ≤ k! √(9k / e)ᵏ` for every
real `t`. -/
theorem abs_iteratedDeriv_tychonoffProfile_le (k : ℕ) (t : ℝ) :
    |iteratedDeriv k tychonoffProfile t| ≤ k ! * √(9 * k / Real.exp 1) ^ k := by
  have h2 : 2 * √(9 * k / (4 * Real.exp 1)) = √(9 * k / Real.exp 1) := by
    rw [show (2 : ℝ) = √(2 ^ 2) by simp, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [iteratedDeriv_tychonoffProfile_eq, ← h2, mul_pow, ← mul_assoc]
  rcases lt_or_ge 0 t with ht | ht
  · simpa using abs_profileDeriv_le_mul_pow k 0 ht
  · rw [profileDeriv_of_nonpos k ht, abs_zero]
    positivity

/-! ### Tychonoff's series -/

/-- **Tychonoff's series** `u(t, x) = ∑ₖ φ⁽ᵏ⁾(t) x²ᵏ / (2k)!`, with `φ = tychonoffProfile`. The
series converges at every point (`TauCeti.PDE.summable_tychonoffSolution`). -/
def tychonoffSolution (t x : ℝ) : ℝ :=
  ∑' k : ℕ, iteratedDeriv k tychonoffProfile t * x ^ (2 * k) / ((2 * k)! : ℝ)

theorem tychonoffSolution_def (t x : ℝ) :
    tychonoffSolution t x =
      ∑' k : ℕ, iteratedDeriv k tychonoffProfile t * x ^ (2 * k) / ((2 * k)! : ℝ) :=
  (rfl)

/-- The `k`-th term of Tychonoff's series is at most `(√(9k / e) x² / k)ᵏ` in absolute value. -/
private theorem abs_tychonoffSolution_term_le (k : ℕ) (t x : ℝ) :
    |iteratedDeriv k tychonoffProfile t * x ^ (2 * k) / ((2 * k)! : ℝ)| ≤
      (√(9 * k / Real.exp 1) * x ^ 2 / k) ^ k := by
  have hfac : ((k ! : ℕ) : ℝ) * (k : ℝ) ^ k ≤ ((2 * k)! : ℕ) := by
    have h := Nat.factorial_mul_pow_le_factorial (m := k) (n := k)
    rw [← two_mul] at h
    calc ((k ! : ℕ) : ℝ) * (k : ℝ) ^ k ≤ ((k ! : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := by
          gcongr; exact_mod_cast k.le_succ
      _ ≤ _ := by exact_mod_cast h
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using abs_iteratedDeriv_tychonoffProfile_le 0 t
  have hpos : (0 : ℝ) < ((2 * k)! : ℕ) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  simp only [abs_mul, abs_pow, pow_mul, sq_abs, div_pow, mul_pow]
  calc |iteratedDeriv k tychonoffProfile t| * (x ^ 2) ^ k
      ≤ k ! * √(9 * k / Real.exp 1) ^ k * (x ^ 2) ^ k := by
        gcongr; exact abs_iteratedDeriv_tychonoffProfile_le k t
    _ ≤ √(9 * k / Real.exp 1) ^ k * (x ^ 2) ^ k / (k : ℝ) ^ k * ((2 * k)! : ℕ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc k ! * √(9 * k / Real.exp 1) ^ k * (x ^ 2) ^ k * (k : ℝ) ^ k
            = √(9 * k / Real.exp 1) ^ k * (x ^ 2) ^ k * (((k ! : ℕ) : ℝ) * (k : ℝ) ^ k) := by
              ring
          _ ≤ _ := by gcongr

/-- **Tychonoff's series converges** absolutely at every point `(t, x)`. -/
theorem summable_tychonoffSolution (t x : ℝ) :
    Summable fun k : ℕ ↦ iteratedDeriv k tychonoffProfile t * x ^ (2 * k) / ((2 * k)! : ℝ) := by
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_two) ?_
  -- Once `k ≥ 36 x⁴`, the ratio `√(9k / e) x² / k` is at most `1 / 2`.
  obtain ⟨N, hN⟩ := exists_nat_ge (36 * x ^ 4)
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right N 1).trans hk
  have hkN : 36 * x ^ 4 ≤ k := hN.trans (by exact_mod_cast (le_max_left N 1).trans hk)
  rw [Real.norm_eq_abs]
  refine (abs_tychonoffSolution_term_le k t x).trans (pow_le_pow_left₀ (by positivity) ?_ k)
  -- `(√(9k / e) x² / k)² = 9 x⁴ / (e k) ≤ 9 x⁴ / k ≤ 1 / 4`.
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hsq : (√(9 * k / Real.exp 1) * x ^ 2 / k) ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    calc 9 * k / Real.exp 1 * (x ^ 2) ^ 2 ≤ 9 * k * (x ^ 2) ^ 2 := by
          rw [div_mul_eq_mul_div]
          exact div_le_self (by positivity) he
      _ ≤ _ := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 hsq

/-- Tychonoff's series sums to `TauCeti.PDE.tychonoffSolution` at every point `(t, x)`. -/
theorem hasSum_tychonoffSolution (t x : ℝ) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k tychonoffProfile t * x ^ (2 * k) / ((2 * k)! : ℝ))
      (tychonoffSolution t x) :=
  (summable_tychonoffSolution t x).hasSum

/-- Tychonoff's series vanishes for `t ≤ 0`. -/
theorem tychonoffSolution_of_nonpos (ht : t ≤ 0) (x : ℝ) : tychonoffSolution t x = 0 := by
  simp [tychonoffSolution_def, iteratedDeriv_tychonoffProfile_of_nonpos _ ht]

/-- At `x = 0` Tychonoff's series reduces to its first term, the profile; in particular it is
positive for `t > 0` (`TauCeti.PDE.tychonoffProfile_pos`). -/
@[simp]
theorem tychonoffSolution_apply_zero (t : ℝ) : tychonoffSolution t 0 = tychonoffProfile t := by
  rw [tychonoffSolution_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

end PDE

end TauCeti
