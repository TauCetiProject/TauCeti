/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay

/-!
# Reid's contour integrals

Reid's functions (DLMF §9.13(ii)) are integrals of `t^{−p} exp(z t − t³/3)` over paths in the
`t`-plane that go to infinity along the rays `ph t = 0, 2π/3, 4π/3, 2π`, on which `t³ > 0`. They
generalize the Airy functions, which are the case `p = 0`, and solve the third-order equation
`w''' − z w' + (p − 1) w = 0`.

In the logarithmic variable `t = e^w` the integrand is the entire function
`TauCeti.reidKernel z p w = exp(−p w + z e^w − e^{3w}/3)`, so that a power `t^{−p}` with complex `p`
has the branch given by `ph t = Im w`. `TauCeti.reidPath z p α β` is the integral over the path that
comes in along `ph t = α` to the unit circle, follows the circle to `ph t = β`, and goes out along
that ray.

The index `k : Fin 3` below is DLMF's index minus one: `reidAiryA 0, 1, 2` are `A₁, A₂, A₃` and
`reidAiryB 0, 1, 2` are `B₁, B₂, B₃`. DLMF takes `p` to be an integer `≤ 0` in `B_k`; here `p` is
complex, and the ray integral converges for `Re p < 1`. For `Re p ≥ 1` it diverges, and `reidAiryB`
is `0` by convention; no finite part is taken.

## Main definitions

* `TauCeti.reidKernel`, `TauCeti.reidPath`: the integrand and its path integrals.
* `TauCeti.reidAiryA`: the contour integrals `A_k(z, p)` for complex `p` (DLMF 9.13.25).
* `TauCeti.reidAiryB0`: the integral `B₀(z, p)` over the unit circle for integers `p`
  (DLMF 9.13.26).
* `TauCeti.reidAiryB`: the ray integrals `B_k(z, p)` (DLMF 9.13.27).

## Main results

* `TauCeti.reidAiryA_zero_zero`, `TauCeti.reidAiryA_one_zero`, `TauCeti.reidAiryA_two_zero`,
  `TauCeti.reidAiryB0_zero`, `TauCeti.reidAiryB_zero_zero`: the case `p = 0`, in terms of `Ai` and
  the Scorer function `Hi` (DLMF 9.13.28–9.13.30).
* `TauCeti.reidAiryA_ode`, `TauCeti.reidAiryB0_ode`, `TauCeti.reidAiryB_ode`: Reid's equation
  `w''' − z w' + (p − 1) w = 0` (DLMF 9.13.31). The derivative in `z` lowers `p` by one
  (`TauCeti.hasDerivAt_reidAiryA` and its analogues, for `B_k` with `Re p < 1`), and all three
  functions are entire in `z`.
* `TauCeti.reidAiryA_difference`, `TauCeti.reidAiryB0_difference`,
  `TauCeti.reidAiryB_difference`: the difference equation
  `f(p − 3) − z f(p − 1) + (p − 1) f(p) = 0` (DLMF 9.13.32), for `B_k` with `Re p < 1`.
* `TauCeti.reidAiryA_one_eq`, `TauCeti.reidAiryA_two_eq`,
  `TauCeti.reidAiryB_eq_mul_reidAiryB_zero`: `A₂`, `A₃` and `B_k` are multiples of `A₁` and `B₁` at
  a rotated `z` (DLMF 9.13.33 for `A_k`).
* `TauCeti.reidAiry_connection_sum`: `A₁ + A₂ + A₃ + B₀ = 0` for integers `p` (DLMF 9.13.34).
* `TauCeti.reidAiryB_one_sub_reidAiryB_two`, `TauCeti.reidAiryB_two_sub_cexp_mul_reidAiryB_zero`,
  `TauCeti.reidAiryB_two_sub_reidAiryB_zero`, `TauCeti.reidAiryB_zero_sub_reidAiryB_one`: for
  `Re p < 1`, the `A_k` as differences of the `B_k` (DLMF 9.13.35–9.13.37). In 9.13.36 a factor
  `e^{−2πip}` appears, which is `1` for integers `p`.
* `TauCeti.reidAiryB0_of_nonpos`, `TauCeti.reidAiryB0_natCast_add_one`: `B₀(z, p)` is `0` for
  integers `p ≤ 0`, and for `p ≥ 1` it is the Taylor coefficient of `t^{p−1}` in `exp(z t − t³/3)`.

## References

* F. W. J. Olver, Chapter 9 of the NIST Digital Library of Mathematical Functions, Release
  1.2.8 of 2026-09-15, §9.13(ii), <https://dlmf.nist.gov/9.13.ii>.

The definitions, the kernel identities, and the derivations of the difference equation and the
rotation formulas are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Airy/GeneralizedContours/ReidIntegrals.lean`. The formulas for `p = 0` are derived here from
the connection formulas between the `A_k` and the `B_k`, instead of from initial values.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

namespace TauCeti

/-! ### Definitions -/

/-- Reid's integrand `t^{−p} exp(z t − t³/3)` in the logarithmic variable `t = e^w`. -/
def reidKernel (z p w : ℂ) : ℂ := cexp (-p * w + z * cexp w - cexp (3 * w) / 3)

/-- The defining equation of `TauCeti.reidKernel`. -/
theorem reidKernel_def (z p w : ℂ) :
    reidKernel z p w = cexp (-p * w + z * cexp w - cexp (3 * w) / 3) := (rfl)

/-- The integral of `t^{−p} exp(z t − t³/3) dt` over the path that comes in from infinity along
the ray `ph t = α` to the unit circle, follows the unit circle from `α` to `β`, and goes out to
infinity along `ph t = β`. -/
def reidPath (z p : ℂ) (α β : ℝ) : ℂ :=
  -(∫ r in Ioi (1 : ℝ), cexp (α * I) * reidKernel z p (Real.log r + α * I)) +
    (∫ θ in α..β, I * cexp (θ * I) * reidKernel z p (θ * I)) +
    ∫ r in Ioi (1 : ℝ), cexp (β * I) * reidKernel z p (Real.log r + β * I)

/-- The defining equation of `TauCeti.reidPath`. -/
theorem reidPath_def (z p : ℂ) (α β : ℝ) :
    reidPath z p α β =
      -(∫ r in Ioi (1 : ℝ), cexp (α * I) * reidKernel z p (Real.log r + α * I)) +
        (∫ θ in α..β, I * cexp (θ * I) * reidKernel z p (θ * I)) +
        ∫ r in Ioi (1 : ℝ), cexp (β * I) * reidKernel z p (Real.log r + β * I) := (rfl)

/-- The integral over the path from the ray `ph t = α` back to itself is `0`. -/
@[simp]
theorem reidPath_self (z p : ℂ) (α : ℝ) : reidPath z p α α = 0 := by
  rw [reidPath_def, intervalIntegral.integral_same]
  ring

/-- Reversing the path changes the sign of the integral. -/
theorem reidPath_symm (z p : ℂ) (α β : ℝ) : reidPath z p β α = -reidPath z p α β := by
  rw [reidPath_def, reidPath_def, intervalIntegral.integral_symm]
  ring

/-- Reid's contour integrals `A_k(z, p)` (DLMF 9.13.25), with the index `k : Fin 3` standing for
DLMF's `k − 1`. -/
def reidAiryA (k : Fin 3) (z p : ℂ) : ℂ :=
  (2 * π * I)⁻¹ *
    match k with
    | 0 => reidPath z p (4 * π / 3) (2 * π / 3)
    | 1 => reidPath z p (2 * π) (4 * π / 3)
    | 2 => reidPath z p (2 * π / 3) 0

/-- Reid's `A₁(z, p)`: the path comes in along `ph t = 4π/3` and goes out along `ph t = 2π/3`. -/
theorem reidAiryA_zero (z p : ℂ) :
    reidAiryA 0 z p = (2 * π * I)⁻¹ * reidPath z p (4 * π / 3) (2 * π / 3) := (rfl)

/-- Reid's `A₂(z, p)`: the path comes in along `ph t = 2π` and goes out along `ph t = 4π/3`. -/
theorem reidAiryA_one (z p : ℂ) :
    reidAiryA 1 z p = (2 * π * I)⁻¹ * reidPath z p (2 * π) (4 * π / 3) := (rfl)

/-- Reid's `A₃(z, p)`: the path comes in along `ph t = 2π/3` and goes out along `ph t = 0`. -/
theorem reidAiryA_two (z p : ℂ) :
    reidAiryA 2 z p = (2 * π * I)⁻¹ * reidPath z p (2 * π / 3) 0 := (rfl)

/-- Reid's integral `B₀(z, p)` over the positively oriented unit circle, for integers `p`
(DLMF 9.13.26). -/
def reidAiryB0 (z : ℂ) (p : ℤ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), I * cexp (θ * I) * reidKernel z p (θ * I)

/-- The defining equation of `TauCeti.reidAiryB0`. -/
theorem reidAiryB0_def (z : ℂ) (p : ℤ) :
    reidAiryB0 z p =
      (2 * π * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), I * cexp (θ * I) * reidKernel z p (θ * I) := (rfl)

/-- Reid's integrals `B_k(z, p)` of `t^{−p} exp(z t − t³/3)` over the ray from `0` to infinity
along `ph t = 2πk/3` (DLMF 9.13.27), with the index `k : Fin 3` standing for DLMF's `k − 1`. The
integral converges for `Re p < 1`; for `Re p ≥ 1` it diverges at `t = 0` and the value is `0`
(`TauCeti.reidAiryB_eq_zero_of_one_le_re`), not a finite part of the integral. -/
def reidAiryB (k : Fin 3) (z p : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp ((2 * π * k / 3 : ℝ) * I) *
    reidKernel z p (Real.log r + (2 * π * k / 3 : ℝ) * I)

/-- The defining equation of `TauCeti.reidAiryB`. -/
theorem reidAiryB_def (k : Fin 3) (z p : ℂ) :
    reidAiryB k z p = ∫ r in Ioi (0 : ℝ), cexp ((2 * π * k / 3 : ℝ) * I) *
      reidKernel z p (Real.log r + (2 * π * k / 3 : ℝ) * I) := (rfl)

/-! ### The kernel -/

/-- Multiplication by `t = e^w` lowers the parameter `p` of the kernel by one. -/
theorem cexp_mul_reidKernel (z p w : ℂ) : cexp w * reidKernel z p w = reidKernel z (p - 1) w := by
  rw [reidKernel_def, reidKernel_def, ← exp_add]
  ring_nf

/-- The dependence of the kernel on `z` is through the factor `exp(z e^w)`. -/
theorem reidKernel_eq_cexp_mul (z p w : ℂ) :
    reidKernel z p w = cexp (z * cexp w) * reidKernel 0 p w := by
  rw [reidKernel_def, reidKernel_def, ← exp_add]
  ring_nf

/-- The kernel is an entire function of the logarithmic variable. -/
@[fun_prop]
theorem differentiable_reidKernel (z p : ℂ) : Differentiable ℂ (reidKernel z p) := by
  rw [funext (reidKernel_def z p)]
  fun_prop

/-- The kernel is continuous in the logarithmic variable. -/
@[fun_prop]
theorem continuous_reidKernel (z p : ℂ) : Continuous (reidKernel z p) :=
  (differentiable_reidKernel z p).continuous

/-- The integrals over the paths from `ph t = α` to `ph t = β` and from `ph t = β` to `ph t = γ`
add up to the integral over the path from `ph t = α` to `ph t = γ`. -/
theorem reidPath_add_reidPath (z p : ℂ) (α β γ : ℝ) :
    reidPath z p α β + reidPath z p β γ = reidPath z p α γ := by
  have hc : Continuous fun θ : ℝ => I * cexp (θ * I) * reidKernel z p (θ * I) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable α β) (hc.intervalIntegrable β γ)
  rw [reidPath_def, reidPath_def, reidPath_def]
  linear_combination h

/-- The kernel identity behind Reid's differential and difference equations: with `t = e^w`,
`d/dt (t^{1−p} exp(z t − t³/3)) = −(t^{3−p} − z t^{1−p} + (p − 1) t^{−p}) exp(z t − t³/3)`. -/
theorem hasDerivAt_reidKernel_sub_one (z p w : ℂ) :
    HasDerivAt (reidKernel z (p - 1))
      (cexp w * -(reidKernel z (p - 3) w - z * reidKernel z (p - 1) w +
        (p - 1) * reidKernel z p w)) w := by
  have h3 : HasDerivAt (fun w => cexp (3 * w) / 3) (cexp (3 * w)) w := by
    simpa using (((hasDerivAt_id w).const_mul 3).cexp).div_const 3
  have h := (((hasDerivAt_id w).const_mul (-(p - 1))).add ((hasDerivAt_exp w).const_mul z)).sub h3
  rw [funext (reidKernel_def z (p - 1))]
  refine h.cexp.congr_deriv ?_
  have e3 : reidKernel z (p - 3) w = cexp w ^ 2 * reidKernel z (p - 1) w := by
    rw [pow_two, mul_assoc, cexp_mul_reidKernel, cexp_mul_reidKernel]
    ring_nf
  have e0 : cexp (3 * w) = cexp w ^ 3 := by rw [← exp_natCast_mul]; norm_num
  simp only [Pi.add_apply, Pi.sub_apply, id, mul_one]
  rw [← reidKernel_def, e3, e0]
  linear_combination (p - 1) * cexp_mul_reidKernel z p w

/-- A bound for the kernel in the closed unit disc `|t| ≤ 1`, that is, for `Re w ≤ 0`. -/
private theorem norm_reidKernel_le (z p : ℂ) {w : ℂ} (hw : w.re ≤ 0) :
    ‖reidKernel z p w‖ ≤ Real.exp (-p.re * w.re + p.im * w.im + ‖z‖ + 1 / 3) := by
  have h1 : (z * cexp w).re ≤ ‖z‖ := (re_le_norm _).trans <| by
    rw [norm_mul, norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg z) (Real.exp_le_one_iff.2 hw)
  have h2 : -(cexp (3 * w) / 3).re ≤ 1 / 3 := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [norm_div, norm_exp, norm_ofNat]
    gcongr
    exact Real.exp_le_one_iff.2 (by rw [← ofReal_ofNat, re_ofReal_mul]; linarith)
  rw [reidKernel_def, norm_exp, Real.exp_le_exp, sub_re, add_re, neg_mul, neg_re, mul_re]
  linarith

/-- The angles `2πn/3` of the rays on which `t³ > 0`. -/
private def rayAngle (n : ℤ) : ℝ := 2 * π * n / 3

private theorem rayAngle_def (n : ℤ) : rayAngle n = 2 * π * n / 3 := rfl

private theorem cexp_rayAngle_mul_I_pow_three (n : ℤ) : cexp (rayAngle n * I) ^ 3 = 1 := by
  rw [← exp_natCast_mul, rayAngle_def]
  convert exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

/-- Turning the variable `t` by an angle `2πn/3` turns `z`. -/
private theorem reidKernel_add_rayAngle_mul_I (z p w : ℂ) (n : ℤ) :
    reidKernel z p (w + rayAngle n * I) =
      cexp (-p * (rayAngle n * I)) * reidKernel (z * cexp (rayAngle n * I)) p w := by
  have h3 : cexp (3 * (w + rayAngle n * I)) = cexp (3 * w) := by
    rw [mul_add, exp_add, show cexp (3 * (rayAngle n * I)) = cexp (rayAngle n * I) ^ 3 by
      rw [← exp_natCast_mul]; norm_num, cexp_rayAngle_mul_I_pow_three, mul_one]
  rw [reidKernel_def, reidKernel_def, h3, ← exp_add, exp_add w]
  ring_nf

/-- The kernel changes by the factor `e^{−2πip}` when the variable `t` turns once around the
origin. -/
theorem reidKernel_add_two_pi_mul_I (z p w : ℂ) :
    reidKernel z p (w + 2 * π * I) = cexp (-p * (2 * π * I)) * reidKernel z p w := by
  have h := reidKernel_add_rayAngle_mul_I z p w 3
  rw [show (rayAngle 3 : ℂ) * I = 2 * π * I by rw [rayAngle_def]; push_cast; ring,
    exp_two_pi_mul_I, mul_one] at h
  exact h

/-- For integers `p` the kernel is a function of `t = e^w`. -/
theorem reidKernel_intCast_add_two_pi_mul_I (z : ℂ) (p : ℤ) (w : ℂ) :
    reidKernel z p (w + 2 * π * I) = reidKernel z p w := by
  have h : cexp (-(p : ℂ) * (2 * π * I)) = 1 := by exact_mod_cast exp_int_mul_two_pi_mul_I (-p)
  rw [reidKernel_add_two_pi_mul_I, h, one_mul]

/-! ### Rays

On the rays `ph t = 2πn/3` the cube `t³` is positive, so the integrand decays. -/

/-- The integral of `t^{−p} exp(z t − t³/3)` along the ray `ph t = 2πn/3`, from `|t| = a`. -/
private def rayIntegral (z p : ℂ) (n : ℤ) (a : ℝ) : ℂ :=
  ∫ r in Ioi a, cexp (rayAngle n * I) * reidKernel z p (Real.log r + rayAngle n * I)

private theorem rayIntegral_def (z p : ℂ) (n : ℤ) (a : ℝ) :
    rayIntegral z p n a =
      ∫ r in Ioi a, cexp (rayAngle n * I) * reidKernel z p (Real.log r + rayAngle n * I) := rfl

/-- On the ray `ph t = 2πn/3`, the kernel is a constant times the power-decay kernel
`t^{−p} exp(z e^{2πin/3} t − t³/3)`. -/
private theorem reidKernel_log_add (n : ℤ) (z p : ℂ) {r : ℝ} (hr : 0 < r) :
    reidKernel z p (Real.log r + rayAngle n * I) = cexp (-p * (rayAngle n * I)) *
      ((r : ℂ) ^ (-p) * cexp (z * cexp (rayAngle n * I) * r -
        ((1 / 3 * r ^ (3 : ℝ) : ℝ) : ℂ))) := by
  have hl : cexp (Real.log r) = r := by rw [← ofReal_exp, Real.exp_log hr]
  have hl3 : cexp (3 * Real.log r) = (r : ℂ) ^ 3 := by rw [← hl, ← exp_natCast_mul]; norm_num
  rw [reidKernel_add_rayAngle_mul_I, reidKernel_def,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), ← ofReal_log hr.le, hl, hl3, Real.rpow_ofNat]
  simp only [← exp_add]
  congr 1
  push_cast
  ring

/-- On the ray `ph t = 2πn/3`, the kernel has a constant multiple of the norm of the power-decay
kernel with the real exponent `−Re p`. -/
private theorem norm_reidKernel_log_add (n : ℤ) (z p : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖reidKernel z p (Real.log r + rayAngle n * I)‖ = ‖cexp (-p * (rayAngle n * I))‖ *
      ‖(r : ℂ) ^ ((-p.re : ℝ) : ℂ) * cexp (z * cexp (rayAngle n * I) * r -
        ((1 / 3 * r ^ (3 : ℝ) : ℝ) : ℂ))‖ := by
  rw [reidKernel_log_add n z p hr, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hr,
    norm_cpow_eq_rpow_re_of_pos hr, neg_re, ofReal_re]

/-- The integrals along the rays converge at `t = 0` for `Re p < 1`, and at infinity for all `p`.
(For `r < 0` the integrand takes the value at `|r|`.) -/
private theorem integrableOn_ray (n : ℤ) (z p : ℂ) {a : ℝ} (h : 0 < a ∨ p.re < 1) :
    IntegrableOn (fun r : ℝ => cexp (rayAngle n * I) *
      reidKernel z p (Real.log r + rayAngle n * I)) (Ioi a) := by
  -- Compare with the power-decay kernel `r ^ q exp(z r − r³/3)`.
  have key {b q : ℝ} (hb : 0 ≤ b) (hq : -1 < q) (hle : ∀ r ∈ Ioi b, r ^ (-p.re) ≤ r ^ q) :
      IntegrableOn (fun r : ℝ => cexp (rayAngle n * I) *
        reidKernel z p (Real.log r + rayAngle n * I)) (Ioi b) := by
    refine (((integrableOn_cpow_mul_cexp_mul_sub_mul_rpow (p := 3) (b := 1 / 3) (by norm_num) hq
      (by norm_num) (z * cexp (rayAngle n * I))).mono_set (Ioi_subset_Ioi hb)).norm.const_mul
        ‖cexp (-p * (rayAngle n * I))‖).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hb.trans_lt hr
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_reidKernel_log_add n z p hr0, norm_mul,
      norm_mul ((r : ℂ) ^ _), norm_cpow_eq_rpow_re_of_pos hr0, norm_cpow_eq_rpow_re_of_pos hr0,
      ofReal_re, ofReal_re]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle r hr) (norm_nonneg _))
      (norm_nonneg _)
  rcases h with h | h
  · have h1 := key (q := max (-p.re) 0) zero_le_one
      (neg_one_lt_zero.trans_le (le_max_right _ _)) fun r hr =>
        Real.rpow_le_rpow_of_exponent_le (mem_Ioi.1 hr).le (le_max_left _ _)
    have hc : ContinuousOn (fun r : ℝ => cexp (rayAngle n * I) *
        reidKernel z p (Real.log r + rayAngle n * I)) (Icc a 1) := by
      have hlog : ContinuousOn Real.log (Icc a 1) :=
        Real.continuousOn_log.mono fun r hr => (h.trans_le hr.1).ne'
      exact continuousOn_const.mul ((continuous_reidKernel z p).comp_continuousOn
        ((continuous_ofReal.comp_continuousOn hlog).add continuousOn_const))
    refine ((hc.integrableOn_Icc (μ := volume)).union h1).mono_set fun r hr => ?_
    exact (le_or_gt r 1).imp (fun h' => ⟨(mem_Ioi.1 hr).le, h'⟩) id
  · have h0 := key (b := -0) neg_zero.ge (by linarith : -1 < -p.re) fun _ _ => le_rfl
    have hneg := h0.comp_neg_Iio
    simp only [Real.log_neg_eq_log] at hneg
    rw [neg_zero] at h0
    refine (((integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).2 hneg).union h0).mono_set ?_
    rw [Iic_union_Ioi]
    exact subset_univ _

/-- The kernel tends to `0` at infinity along the rays `ph t = 2πn/3`. -/
private theorem tendsto_reidKernel_atTop (n : ℤ) (z p : ℂ) :
    Tendsto (fun r : ℝ => reidKernel z p (Real.log r + rayAngle n * I)) atTop (𝓝 0) := by
  have h := ((tendsto_cpow_mul_cexp_mul_sub_mul_rpow_atTop (p := 3) (q := -p.re) (b := 1 / 3)
    (by norm_num) (by norm_num) (z * cexp (rayAngle n * I))).norm).const_mul
      ‖cexp (-p * (rayAngle n * I))‖
  rw [norm_zero, mul_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [norm_reidKernel_log_add n z p hr]

/-- If `F' = e^w g(w)`, then `F(log r + iθ)` is a primitive in `r` of the integrand
`e^{iθ} g(log r + iθ)` of a ray integral. -/
private theorem hasDerivAt_comp_log_add {F : ℂ → ℂ} {g : ℂ} {θ r : ℝ} (hr : 0 < r)
    (hF : HasDerivAt F (cexp (Real.log r + θ * I) * g) (Real.log r + θ * I)) :
    HasDerivAt (fun r : ℝ => F (Real.log r + θ * I)) (cexp (θ * I) * g) r := by
  have h := hF.comp r (((Real.hasDerivAt_log hr.ne').ofReal_comp).add_const (θ * I))
  refine h.congr_deriv ?_
  rw [exp_add, ← ofReal_exp, Real.exp_log hr, ofReal_inv]
  field_simp [ofReal_ne_zero.2 hr.ne']

/-- The fundamental theorem of calculus along the arc of radius `e^s` from `ph t = α` to
`ph t = β`. -/
private theorem integral_arc_eq_sub {F g : ℂ → ℂ} (hF : ∀ w, HasDerivAt F (cexp w * g w) w)
    (s α β : ℝ) :
    ∫ θ in α..β, I * cexp (s + θ * I) * g (s + θ * I) = F (s + β * I) - F (s + α * I) := by
  have hg : Continuous fun w => cexp w * g w := by
    have hd : Differentiable ℂ F := fun w => (hF w).differentiableAt
    simpa only [funext fun w => (hF w).deriv] using (hd.contDiff (n := 1)).continuous_deriv le_rfl
  simp only [mul_assoc]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ => F (s + θ * I))
    (fun θ _ => ?_) ((continuous_const.mul (hg.comp (by fun_prop :
      Continuous fun θ : ℝ => (s + θ * I : ℂ)))).intervalIntegrable _ _)
  have h := (hF (s + θ * I)).comp (θ : ℂ)
    (((hasDerivAt_id (θ : ℂ)).mul_const I).const_add (s : ℂ))
  exact h.comp_ofReal.congr_deriv (by ring)

/-! ### Derivatives in `z` -/

/-- Differentiation in `z` of an integral of the kernel along a curve `w`, with weight `c`. -/
private theorem hasDerivAt_integral_reidKernel {μ : Measure ℝ} {c w : ℝ → ℂ}
    (hw : Measurable w) (p z : ℂ)
    (hint : Integrable (fun t => cexp (((‖z‖ + 1) * ‖cexp (w t)‖ : ℝ)) *
      (c t * reidKernel 0 p (w t))) μ) :
    HasDerivAt (fun z => ∫ t, c t * reidKernel z p (w t) ∂μ)
      (∫ t, c t * reidKernel z (p - 1) (w t) ∂μ) z := by
  have hd (z' v : ℂ) : HasDerivAt (reidKernel · p v) (reidKernel z' (p - 1) v) z' := by
    rw [funext fun z => reidKernel_eq_cexp_mul z p v]
    refine ((((hasDerivAt_id z').mul_const (cexp v)).cexp).mul_const _).congr_deriv ?_
    rw [← cexp_mul_reidKernel, reidKernel_eq_cexp_mul z']
    simp only [id]
    ring
  have hF (z' : ℂ) (t : ℝ) : c t * reidKernel z' p (w t) =
      cexp (z' * cexp (w t) - ((‖z‖ + 1) * ‖cexp (w t)‖ : ℝ)) *
        (cexp (((‖z‖ + 1) * ‖cexp (w t)‖ : ℝ)) * (c t * reidKernel 0 p (w t))) := by
    rw [← mul_assoc, ← exp_add, sub_add_cancel, reidKernel_eq_cexp_mul z']
    ring
  have h := hasDerivAt_integral_of_dominated_of_differentiableOn (μ := μ)
    (F := fun z t => c t * reidKernel z p (w t)) Metric.isOpen_ball
    (Metric.mem_ball_self (x := z) one_pos) (fun z' _ => ?_)
    (ae_of_all _ fun t z' hz' => ?_) hint.norm
    (ae_of_all _ fun t z' _ => ((hd z' (w t)).const_mul (c t)).differentiableAt
      |>.differentiableWithinAt)
  · simpa only [((hd z _).const_mul _).deriv] using h
  · simp only [hF z']
    exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable
  · have hz : ‖z'‖ ≤ ‖z‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' z' z, mem_ball_iff_norm.1 hz']
    rw [hF z', norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_exp, Real.exp_le_one_iff, sub_re, ofReal_re, sub_nonpos]
    exact (re_le_norm _).trans (by rw [norm_mul]; gcongr)

private theorem hasDerivAt_rayIntegral (n : ℤ) (p z : ℂ) {a : ℝ} (h : 0 < a ∨ p.re < 1) :
    HasDerivAt (fun z => rayIntegral z p n a) (rayIntegral z (p - 1) n a) z := by
  refine hasDerivAt_integral_reidKernel (c := fun _ => cexp (rayAngle n * I)) (by fun_prop) p z ?_
  -- The bound is the integrand at the point `(‖z‖ + 1) e^{−2πin/3}`.
  refine Integrable.congr (integrableOn_ray n ((‖z‖ + 1 : ℝ) * cexp (-(rayAngle n * I))) p h)
    (ae_of_all _ fun r => ?_)
  have hz : ((‖z‖ + 1 : ℝ) * cexp (-(rayAngle n * I))) * cexp (Real.log r + rayAngle n * I) =
      ((‖z‖ + 1) * ‖cexp (Real.log r + rayAngle n * I)‖ : ℝ) := by
    rw [norm_exp, mul_assoc, ← exp_add, show (Real.log r + rayAngle n * I : ℂ).re = Real.log r by
      simp, neg_add_cancel_comm_assoc]
    push_cast
    rfl
  dsimp only
  rw [reidKernel_eq_cexp_mul (_ * _), hz, mul_left_comm]

private theorem hasDerivAt_arcIntegral (p : ℂ) (α β : ℝ) (z : ℂ) :
    HasDerivAt (fun z => ∫ θ in α..β, I * cexp (θ * I) * reidKernel z p (θ * I))
      (∫ θ in α..β, I * cexp (θ * I) * reidKernel z (p - 1) (θ * I)) z := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  refine (hasDerivAt_integral_reidKernel (by fun_prop) p z ?_).const_smul _
  exact intervalIntegrable_iff.1 (Continuous.intervalIntegrable (by fun_prop) _ _)

private theorem hasDerivAt_reidPath (m n : ℤ) (p z : ℂ) :
    HasDerivAt (fun z => reidPath z p (rayAngle m) (rayAngle n))
      (reidPath z (p - 1) (rayAngle m) (rayAngle n)) z :=
  ((hasDerivAt_rayIntegral m p z (.inl one_pos)).neg.add (hasDerivAt_arcIntegral p _ _ z)).add
    (hasDerivAt_rayIntegral n p z (.inl one_pos))

/-! ### Paths through the origin -/

/-- For `Re p < 0`, the kernel tends to `0` as `t → 0`, uniformly for `ph t` in a bounded set. -/
private theorem exists_tendsto_zero_norm_reidKernel_le (z : ℂ) {p : ℂ} (hp : p.re < 0) (C : ℝ) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] 0, ∀ θ : ℝ, |θ| ≤ C →
      ‖reidKernel z p (Real.log r + θ * I)‖ ≤ b r := by
  refine ⟨fun r => Real.exp (-p.re * Real.log r + (|p.im| * C + ‖z‖ + 1 / 3)),
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (neg_pos.2 hp))), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr θ hθ
  have hre : (Real.log r + θ * I : ℂ).re = Real.log r := by simp
  have him : (Real.log r + θ * I : ℂ).im = θ := by simp
  refine (norm_reidKernel_le z p (hre.trans_le (Real.log_nonpos hr.1.le hr.2))).trans ?_
  have : p.im * θ ≤ |p.im| * C := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  rw [hre, him, Real.exp_le_exp]
  linarith

/-- The ray integral depends continuously on its starting point `a` as `a → 0+`. -/
private theorem tendsto_rayIntegral (n : ℤ) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    Tendsto (rayIntegral z p n) (𝓝[>] 0) (𝓝 (rayIntegral z p n 0)) :=
  ((integrableOn_ray n z p (.inr hp)).continuousOn_Ici_primitive_Ioi 0 self_mem_Ici).mono
    Ioi_subset_Ici_self

/-- For `Re p < 1`, a path between two of the rays `ph t = 2πn/3` can be drawn through the origin:
it comes in along the whole first ray and goes out along the whole second ray. -/
private theorem reidPath_eq_sub (m n : ℤ) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    reidPath z p (rayAngle m) (rayAngle n) = rayIntegral z p n 0 - rayIntegral z p m 0 := by
  -- `F` is a primitive of the integrand in the logarithmic variable.
  obtain ⟨F, hF⟩ := (differentiable_reidKernel z (p - 1)).isExactOn_univ
  have hF' (w : ℂ) : HasDerivAt F (cexp w * reidKernel z p w) w := by
    rw [cexp_mul_reidKernel]
    exact hF w (mem_univ w)
  have hray (n : ℤ) {r : ℝ} (hr : 0 < r) : rayIntegral z p n r - rayIntegral z p n 1 =
      F (rayAngle n * I) - F (Real.log r + rayAngle n * I) := by
    have hd (t : ℝ) (ht : t ∈ [[r, 1]]) := hasDerivAt_comp_log_add
      ((lt_min hr one_pos).trans_le ht.1) (hF' (Real.log t + rayAngle n * I))
    have hi1 : IntervalIntegrable _ volume r 1 := intervalIntegrable_iff.2 <|
      (integrableOn_ray n z p (.inr hp)).mono_set fun t ht => (lt_min hr one_pos).trans ht.1
    rw [rayIntegral_def, rayIntegral_def, ← intervalIntegral.integral_interval_add_Ioi' hi1
      (integrableOn_ray n z p (.inr hp)), add_sub_cancel_right,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1]
    simp
  set α := rayAngle m
  set β := rayAngle n
  have harc (s : ℝ) := integral_arc_eq_sub hF' s α β
  -- The arc of radius `r` contributes nothing in the limit `r → 0+`.
  have hzero : Tendsto (fun r : ℝ => F (Real.log r + β * I) - F (Real.log r + α * I))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨b, hb, hle⟩ := exists_tendsto_zero_norm_reidKernel_le z (p := p - 1)
      (by simpa using hp) (|α| + |β|)
    have hb' := hb.mul_const |β - α|
    rw [zero_mul] at hb'
    refine squeeze_zero_norm' ?_ hb'
    filter_upwards [hle] with r hr
    rw [← harc]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [mul_assoc, cexp_mul_reidKernel, norm_mul, norm_I, one_mul]
    refine hr θ (abs_le.2 ⟨?_, ?_⟩)
    · refine le_trans (le_min ?_ ?_) hθ.1.le <;>
        linarith [neg_abs_le α, neg_abs_le β, abs_nonneg α, abs_nonneg β]
    · refine hθ.2.trans (max_le ?_ ?_) <;>
        linarith [le_abs_self α, le_abs_self β, abs_nonneg α, abs_nonneg β]
  have hlim := ((tendsto_rayIntegral n z hp).sub (tendsto_rayIntegral m z hp)).add hzero
  rw [add_zero] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h0 := harc 0
  simp only [ofReal_zero, zero_add] at h0
  rw [reidPath_def, h0, ← rayIntegral_def, ← rayIntegral_def]
  linear_combination hray m hr - hray n hr

/-! ### The difference equation -/

private theorem rayIntegral_difference_of_pos (n : ℤ) (z p : ℂ) {a : ℝ} (ha : 0 < a) :
    rayIntegral z (p - 3) n a - z * rayIntegral z (p - 1) n a + (p - 1) * rayIntegral z p n a =
      reidKernel z (p - 1) (Real.log a + rayAngle n * I) := by
  have h3 := integrableOn_ray n z (p - 3) (.inl ha)
  have h1 := (integrableOn_ray n z (p - 1) (.inl ha)).const_mul z
  have h0 := (integrableOn_ray n z p (.inl ha)).const_mul (p - 1)
  set θ := rayAngle n
  have h31 : IntegrableOn (fun r : ℝ => cexp (θ * I) * reidKernel z (p - 3) (Real.log r + θ * I) -
      z * (cexp (θ * I) * reidKernel z (p - 1) (Real.log r + θ * I))) (Ioi a) := h3.sub h1
  have hd (r : ℝ) (hr : r ∈ Ici a) := ((hasDerivAt_comp_log_add (ha.trans_le hr)
    (hasDerivAt_reidKernel_sub_one z p (Real.log r + θ * I))).neg).congr_deriv
      (g' := cexp (θ * I) * reidKernel z (p - 3) (Real.log r + θ * I) -
        z * (cexp (θ * I) * reidKernel z (p - 1) (Real.log r + θ * I)) +
        (p - 1) * (cexp (θ * I) * reidKernel z p (Real.log r + θ * I))) (by ring)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h31.add h0)
    (tendsto_reidKernel_atTop n z (p - 1)).neg
  rw [integral_add h31 h0, integral_sub h3 h1, integral_const_mul z, integral_const_mul (p - 1)]
    at hFTC
  simpa only [rayIntegral_def, neg_zero, zero_sub, Pi.neg_apply, neg_neg] using hFTC

private theorem rayIntegral_difference_zero (n : ℤ) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    rayIntegral z (p - 3) n 0 - z * rayIntegral z (p - 1) n 0 + (p - 1) * rayIntegral z p n 0 =
      0 := by
  have hp1 : (p - 1).re < 0 := by rw [sub_re, one_re]; linarith
  have hp3 : (p - 3).re < 1 := by rw [sub_re, re_ofNat]; linarith
  have hlim := ((tendsto_rayIntegral n z hp3).sub
    ((tendsto_rayIntegral n z (hp1.trans one_pos)).const_mul z)).add
      ((tendsto_rayIntegral n z hp).const_mul (p - 1))
  obtain ⟨b, hb, hle⟩ := exists_tendsto_zero_norm_reidKernel_le z hp1 |rayAngle n|
  refine tendsto_nhds_unique (hlim.congr' ?_)
    (squeeze_zero_norm' (hle.mono fun r hr => hr _ le_rfl) hb)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact rayIntegral_difference_of_pos n z p hr

private theorem arcIntegral_difference (z p : ℂ) (α β : ℝ) :
    (∫ θ in α..β, I * cexp (θ * I) * reidKernel z (p - 3) (θ * I)) -
        z * (∫ θ in α..β, I * cexp (θ * I) * reidKernel z (p - 1) (θ * I)) +
        (p - 1) * ∫ θ in α..β, I * cexp (θ * I) * reidKernel z p (θ * I) =
      reidKernel z (p - 1) (α * I) - reidKernel z (p - 1) (β * I) := by
  have h := integral_arc_eq_sub (hasDerivAt_reidKernel_sub_one z p) 0 α β
  simp only [ofReal_zero, zero_add] at h
  rw [← neg_sub (reidKernel z (p - 1) (β * I)), ← h, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub, ← intervalIntegral.integral_add]
  · congr 1 with θ
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem reidPath_difference (m n : ℤ) (z p : ℂ) :
    reidPath z (p - 3) (rayAngle m) (rayAngle n) -
      z * reidPath z (p - 1) (rayAngle m) (rayAngle n) +
        (p - 1) * reidPath z p (rayAngle m) (rayAngle n) = 0 := by
  have h1 := rayIntegral_difference_of_pos m z p one_pos
  have h2 := rayIntegral_difference_of_pos n z p one_pos
  have h3 := arcIntegral_difference z p (rayAngle m) (rayAngle n)
  rw [Real.log_one, ofReal_zero, zero_add] at h1 h2
  simp only [reidPath_def, ← rayIntegral_def]
  linear_combination h2 - h1 + h3

/-! ### Turning the path -/

private theorem rayIntegral_add (z p : ℂ) (m n : ℤ) (a : ℝ) :
    rayIntegral z p (m + n) a = cexp ((1 - p) * (rayAngle n * I)) *
      rayIntegral (z * cexp (rayAngle n * I)) p m a := by
  rw [rayIntegral_def, rayIntegral_def, ← integral_const_mul]
  congr 1 with r
  have h : (rayAngle (m + n) : ℂ) * I = rayAngle m * I + rayAngle n * I := by
    simp only [rayAngle_def]
    push_cast
    ring
  rw [h, ← add_assoc, reidKernel_add_rayAngle_mul_I, exp_add, sub_mul, sub_eq_add_neg, exp_add]
  ring_nf

private theorem reidPath_add (z p : ℂ) (α β : ℝ) (n : ℤ) :
    reidPath z p (α + rayAngle n) (β + rayAngle n) =
      cexp ((1 - p) * (rayAngle n * I)) * reidPath (z * cexp (rayAngle n * I)) p α β := by
  have hK (w : ℂ) : cexp (w + rayAngle n * I) * reidKernel z p (w + rayAngle n * I) =
      cexp ((1 - p) * (rayAngle n * I)) *
        (cexp w * reidKernel (z * cexp (rayAngle n * I)) p w) := by
    rw [reidKernel_add_rayAngle_mul_I, exp_add, sub_mul, sub_eq_add_neg, exp_add]
    ring_nf
  have hR (θ : ℝ) : ∫ r in Ioi (1 : ℝ), cexp ((θ + rayAngle n : ℝ) * I) *
        reidKernel z p (Real.log r + (θ + rayAngle n : ℝ) * I) =
      cexp ((1 - p) * (rayAngle n * I)) * ∫ r in Ioi (1 : ℝ), cexp (θ * I) *
        reidKernel (z * cexp (rayAngle n * I)) p (Real.log r + θ * I) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have h := hK (Real.log r + θ * I)
    have hr0 : cexp (Real.log r) ≠ 0 := exp_ne_zero _
    rw [add_assoc, ← add_mul, exp_add, exp_add (Real.log r : ℂ)] at h
    refine mul_left_cancel₀ hr0 ?_
    push_cast
    linear_combination h
  have hA : ∫ θ in α + rayAngle n..β + rayAngle n, I * cexp (θ * I) * reidKernel z p (θ * I) =
      cexp ((1 - p) * (rayAngle n * I)) * ∫ θ in α..β,
        I * cexp (θ * I) * reidKernel (z * cexp (rayAngle n * I)) p (θ * I) := by
    rw [← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_const_mul]
    congr 1 with θ
    rw [ofReal_add, add_mul]
    linear_combination I * hK (θ * I)
  rw [reidPath_def, reidPath_def, hR, hR, hA]
  ring

/-- The rays `ph t = 2π` and `ph t = 0` differ by the branch of `t^{−p}`. -/
private theorem rayIntegral_three (z p : ℂ) (a : ℝ) :
    rayIntegral z p 3 a = cexp (-p * (2 * π * I)) * rayIntegral z p 0 a := by
  have h := rayIntegral_add z p 0 3 a
  rw [zero_add, show (rayAngle 3 : ℂ) * I = 2 * π * I by rw [rayAngle_def]; push_cast; ring,
    exp_two_pi_mul_I, mul_one, sub_mul, one_mul, sub_eq_add_neg, exp_add, exp_two_pi_mul_I,
    one_mul, ← neg_mul] at h
  exact h

private theorem rayAngle_zero : rayAngle 0 = 0 := by simp [rayAngle_def]

private theorem rayAngle_one : rayAngle 1 = 2 * π / 3 := by simp [rayAngle_def]

private theorem rayAngle_two : rayAngle 2 = 4 * π / 3 := by
  rw [rayAngle_def]
  push_cast
  ring

private theorem rayAngle_three : rayAngle 3 = 2 * π := by
  rw [rayAngle_def]
  push_cast
  ring

/-- Every `A_k` is an integral over a path between two of the rays `ph t = 2πn/3`. -/
private theorem exists_reidAiryA_eq (k : Fin 3) :
    ∃ m n : ℤ, ∀ z p, reidAiryA k z p = (2 * π * I)⁻¹ * reidPath z p (rayAngle m) (rayAngle n) := by
  match k with
  | 0 => exact ⟨2, 1, by simpa only [rayAngle_one, rayAngle_two] using reidAiryA_zero⟩
  | 1 => exact ⟨3, 2, by simpa only [rayAngle_two, rayAngle_three] using reidAiryA_one⟩
  | 2 => exact ⟨1, 0, by simpa only [rayAngle_zero, rayAngle_one] using reidAiryA_two⟩

/-! ### The functions `A_k` -/

/-- The derivative of `A_k(z, p)` in `z` is `A_k(z, p − 1)`. -/
theorem hasDerivAt_reidAiryA (k : Fin 3) (z p : ℂ) :
    HasDerivAt (fun z => reidAiryA k z p) (reidAiryA k z (p - 1)) z := by
  obtain ⟨m, n, h⟩ := exists_reidAiryA_eq k
  simp only [h]
  exact (hasDerivAt_reidPath m n p z).const_mul _

/-- `A_k(z, p)` is an entire function of `z`. -/
@[fun_prop]
theorem differentiable_reidAiryA (k : Fin 3) (p : ℂ) : Differentiable ℂ fun z => reidAiryA k z p :=
  fun z => (hasDerivAt_reidAiryA k z p).differentiableAt

/-- The `n`-th derivative of `A_k(z, p)` in `z` is `A_k(z, p − n)`. -/
theorem iteratedDeriv_reidAiryA (n : ℕ) (k : Fin 3) (z p : ℂ) :
    iteratedDeriv n (fun z => reidAiryA k z p) z = reidAiryA k z (p - n) := by
  have h := iteratedDeriv_eq_of_derivative_tower (F := fun n z => reidAiryA k z (p - n))
    (fun n z => by simpa [sub_sub] using hasDerivAt_reidAiryA k z (p - n)) n
  simpa using congrFun h z

/-- **The difference equation** of `A_k` (DLMF 9.13.32):
`A_k(z, p − 3) − z A_k(z, p − 1) + (p − 1) A_k(z, p) = 0`. -/
theorem reidAiryA_difference (k : Fin 3) (z p : ℂ) :
    reidAiryA k z (p - 3) - z * reidAiryA k z (p - 1) + (p - 1) * reidAiryA k z p = 0 := by
  obtain ⟨m, n, h⟩ := exists_reidAiryA_eq k
  simp only [h]
  linear_combination (2 * π * I : ℂ)⁻¹ * reidPath_difference m n z p

/-- **Reid's equation** for `A_k` (DLMF 9.13.31): `w = A_k(·, p)` solves
`w''' − z w' + (p − 1) w = 0`. -/
theorem reidAiryA_ode (k : Fin 3) (z p : ℂ) :
    iteratedDeriv 3 (fun z => reidAiryA k z p) z - z * deriv (fun z => reidAiryA k z p) z +
      (p - 1) * reidAiryA k z p = 0 := by
  rw [iteratedDeriv_reidAiryA, (hasDerivAt_reidAiryA k z p).deriv]
  exact_mod_cast reidAiryA_difference k z p

/-- **Rotation** (DLMF 9.13.33): `A₂(z, p) = e^{−2(p−1)πi/3} A₁(z e^{2πi/3}, p)`. -/
theorem reidAiryA_one_eq (z p : ℂ) :
    reidAiryA 1 z p =
      cexp (-(2 * (p - 1) * π * I / 3)) * reidAiryA 0 (z * cexp (2 * π * I / 3)) p := by
  have h := reidPath_add z p (4 * π / 3) (2 * π / 3) 1
  rw [rayAngle_one, show 4 * π / 3 + 2 * π / 3 = 2 * π by ring,
    show 2 * π / 3 + 2 * π / 3 = 4 * π / 3 by ring,
    show ((2 * π / 3 : ℝ) : ℂ) * I = 2 * π * I / 3 by push_cast; ring] at h
  rw [reidAiryA_one, reidAiryA_zero, h]
  ring_nf

/-- **Rotation** (DLMF 9.13.33): `A₃(z, p) = e^{2(p−1)πi/3} A₁(z e^{−2πi/3}, p)`. -/
theorem reidAiryA_two_eq (z p : ℂ) :
    reidAiryA 2 z p =
      cexp (2 * (p - 1) * π * I / 3) * reidAiryA 0 (z * cexp (-(2 * π * I / 3))) p := by
  have h := reidPath_add z p (4 * π / 3) (2 * π / 3) (-1)
  rw [show rayAngle (-1) = -(2 * π / 3) by rw [rayAngle_def]; push_cast; ring,
    show 4 * π / 3 + -(2 * π / 3) = 2 * π / 3 by ring, add_neg_cancel,
    show ((-(2 * π / 3) : ℝ) : ℂ) * I = -(2 * π * I / 3) by push_cast; ring] at h
  rw [reidAiryA_two, reidAiryA_zero, h]
  ring_nf

/-! ### The function `B₀` -/

/-- The derivative of `B₀(z, p)` in `z` is `B₀(z, p − 1)`. -/
theorem hasDerivAt_reidAiryB0 (z : ℂ) (p : ℤ) :
    HasDerivAt (fun z => reidAiryB0 z p) (reidAiryB0 z (p - 1)) z := by
  simp only [reidAiryB0_def]
  push_cast
  exact (hasDerivAt_arcIntegral p 0 (2 * π) z).const_mul _

/-- `B₀(z, p)` is an entire function of `z`. -/
@[fun_prop]
theorem differentiable_reidAiryB0 (p : ℤ) : Differentiable ℂ fun z => reidAiryB0 z p :=
  fun z => (hasDerivAt_reidAiryB0 z p).differentiableAt

/-- The `n`-th derivative of `B₀(z, p)` in `z` is `B₀(z, p − n)`. -/
theorem iteratedDeriv_reidAiryB0 (n : ℕ) (z : ℂ) (p : ℤ) :
    iteratedDeriv n (fun z => reidAiryB0 z p) z = reidAiryB0 z (p - n) := by
  have h := iteratedDeriv_eq_of_derivative_tower (F := fun n z => reidAiryB0 z (p - (n : ℕ)))
    (fun n z => by simpa [sub_sub] using hasDerivAt_reidAiryB0 z (p - n)) n
  simpa using congrFun h z

/-- **The difference equation** of `B₀` (DLMF 9.13.32):
`B₀(z, p − 3) − z B₀(z, p − 1) + (p − 1) B₀(z, p) = 0`. -/
theorem reidAiryB0_difference (z : ℂ) (p : ℤ) :
    reidAiryB0 z (p - 3) - z * reidAiryB0 z (p - 1) + (p - 1) * reidAiryB0 z p = 0 := by
  have h2π := reidKernel_intCast_add_two_pi_mul_I z (p - 1) 0
  rw [zero_add] at h2π
  have h := arcIntegral_difference z p 0 (2 * π)
  push_cast at h h2π
  rw [h2π, zero_mul, sub_self] at h
  simp only [reidAiryB0_def]
  push_cast
  linear_combination (2 * π * I : ℂ)⁻¹ * h

/-- **Reid's equation** for `B₀` (DLMF 9.13.31): `w = B₀(·, p)` solves
`w''' − z w' + (p − 1) w = 0`. -/
theorem reidAiryB0_ode (z : ℂ) (p : ℤ) :
    iteratedDeriv 3 (fun z => reidAiryB0 z p) z - z * deriv (fun z => reidAiryB0 z p) z +
      (p - 1) * reidAiryB0 z p = 0 := by
  rw [iteratedDeriv_reidAiryB0, (hasDerivAt_reidAiryB0 z p).deriv]
  exact_mod_cast reidAiryB0_difference z p

/-- `B₀(z, p)` is the mean over the unit circle of `t^{1−p} exp(z t − t³/3)`. -/
private theorem reidAiryB0_eq_integral_circleMap (z : ℂ) (p : ℤ) :
    reidAiryB0 z p = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      circleMap 0 1 θ ^ (1 - p) • cexp (z * circleMap 0 1 θ - circleMap 0 1 θ ^ 3 / 3) := by
  have h (θ : ℝ) : I * cexp (θ * I) * reidKernel z p (θ * I) =
      I * (circleMap 0 1 θ ^ (1 - p) • cexp (z * circleMap 0 1 θ - circleMap 0 1 θ ^ 3 / 3)) := by
    rw [mul_assoc, cexp_mul_reidKernel, reidKernel_def, circleMap_zero, ofReal_one, one_mul,
      ← exp_intCast_mul, ← exp_natCast_mul, smul_eq_mul, ← exp_add]
    push_cast
    ring_nf
  simp only [reidAiryB0_def, h, intervalIntegral.integral_const_mul]
  field_simp

/-- For integers `p ≤ 0`, `B₀(z, p) = 0`, by Cauchy's theorem. -/
theorem reidAiryB0_of_nonpos (z : ℂ) {p : ℤ} (hp : p ≤ 0) : reidAiryB0 z p = 0 := by
  have hd : Differentiable ℂ fun t : ℂ => cexp (z * t - t ^ 3 / 3) := by fun_prop
  rw [reidAiryB0_eq_integral_circleMap,
    (hd.diffContOnCl (s := Metric.ball 0 1)).intervalIntegral_circleMap_zpow_smul_eq_zero
      zero_le_one (by omega), mul_zero]

/-- `B₀(z, n + 1)` is the Taylor coefficient of `tⁿ` in `exp(z t − t³/3)`. -/
theorem reidAiryB0_natCast_add_one (z : ℂ) (n : ℕ) :
    reidAiryB0 z (n + 1) = iteratedDeriv n (fun t => cexp (z * t - t ^ 3 / 3)) 0 / n.factorial := by
  have hd : Differentiable ℂ fun t : ℂ => cexp (z * t - t ^ 3 / 3) := by fun_prop
  have h := HasFPowerSeriesAt.eq_formalMultilinearSeries
    (hd.hasFPowerSeriesOnBall 0 one_pos).hasFPowerSeriesAt (hd.analyticAt 0).hasFPowerSeriesAt
  have hn := congrArg (·.coeff n) h
  simp only [FormalMultilinearSeries.coeff_ofScalars, NNReal.coe_one,
    coeff_cauchyPowerSeries _ _ one_ne_zero, smul_eq_mul] at hn
  rw [← hn, reidAiryB0_eq_integral_circleMap]
  simp

/-- `B₀(z, 1) = 1`. -/
@[simp]
theorem reidAiryB0_one (z : ℂ) : reidAiryB0 z 1 = 1 := by
  simpa using reidAiryB0_natCast_add_one z 0

/-! ### The functions `B_k` -/

private theorem reidAiryB_eq_rayIntegral (k : Fin 3) (z p : ℂ) :
    reidAiryB k z p = rayIntegral z p (k : ℕ) 0 := by
  rw [reidAiryB_def, rayIntegral_def, rayAngle_def, Int.cast_natCast]

/-- The integral defining `B_k(z, p)` converges for `Re p < 1`. -/
theorem integrableOn_reidAiryB (k : Fin 3) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    IntegrableOn (fun r : ℝ => cexp ((2 * π * k / 3 : ℝ) * I) *
      reidKernel z p (Real.log r + (2 * π * k / 3 : ℝ) * I)) (Ioi 0) :=
  by simpa only [rayAngle_def, Int.cast_natCast] using integrableOn_ray (k : ℕ) z p (.inr hp)

/-- For `Re p ≥ 1` the integral defining `B_k(z, p)` diverges at `t = 0`, and `B_k(z, p)` is `0` by
the convention for divergent integrals. -/
theorem reidAiryB_eq_zero_of_one_le_re (k : Fin 3) (z : ℂ) {p : ℂ} (hp : 1 ≤ p.re) :
    reidAiryB k z p = 0 := by
  rw [reidAiryB_eq_rayIntegral, rayIntegral_def]
  refine integral_undef fun h => ?_
  have hK {r : ℝ} (hr : 0 < r) := reidKernel_log_add (k : ℕ) z p hr
  set θ : ℝ := rayAngle (k : ℕ)
  -- Dividing by the nonvanishing factors would make `r ^ (-p)` integrable at `0`.
  have hc : ContinuousOn (fun r : ℝ => cexp ((p - 1) * (θ * I)) *
      cexp (-(z * cexp (θ * I) * r - ((1 / 3 * r ^ (3 : ℝ) : ℝ) : ℂ)))) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop (disch := norm_num))
  have hi := (IntegrableOn.mono_set h Ioo_subset_Ioi_self).continuousOn_mul_of_subset hc
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have := (intervalIntegral.integrableOn_Ioo_cpow_iff one_pos (s := -p)).1 <|
    hi.congr_fun (fun r hr => ?_) measurableSet_Ioo
  · rw [neg_re] at this
    linarith
  · dsimp only
    rw [hK hr.1]
    set E : ℂ := z * cexp (θ * I) * r - ((1 / 3 * r ^ (3 : ℝ) : ℝ) : ℂ)
    have e1 : cexp ((p - 1) * (θ * I)) * cexp (θ * I) * cexp (-p * (θ * I)) = 1 := by
      rw [← exp_add, ← exp_add]
      convert exp_zero using 2
      ring
    have e2 : cexp (-E) * cexp E = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination (r : ℂ) ^ (-p) * cexp (-E) * cexp E * e1 + (r : ℂ) ^ (-p) * e2

/-- **Rotation**: `B_k(z, p) = e^{2(1−p)kπi/3} B₁(z e^{2kπi/3}, p)` for `k = 0, 1, 2`, with
`B₁ = reidAiryB 0`. -/
theorem reidAiryB_eq_mul_reidAiryB_zero (k : Fin 3) (z p : ℂ) :
    reidAiryB k z p =
      cexp (2 * (1 - p) * k * π * I / 3) * reidAiryB 0 (z * cexp (2 * k * π * I / 3)) p := by
  have h := rayIntegral_add z p 0 (k : ℕ) 0
  rw [zero_add, show (rayAngle (k : ℕ) : ℂ) * I = 2 * k * π * I / 3 by
    rw [rayAngle_def]; push_cast; ring] at h
  rw [reidAiryB_eq_rayIntegral, reidAiryB_eq_rayIntegral, h]
  simp only [Fin.val_zero, Nat.cast_zero]
  ring_nf

/-- For `Re p < 1`, the derivative of `B_k(z, p)` in `z` is `B_k(z, p − 1)`. -/
theorem hasDerivAt_reidAiryB (k : Fin 3) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    HasDerivAt (fun z => reidAiryB k z p) (reidAiryB k z (p - 1)) z := by
  simp only [reidAiryB_eq_rayIntegral]
  exact hasDerivAt_rayIntegral k p z (.inr hp)

/-- `B_k(z, p)` is an entire function of `z`. For `Re p ≥ 1` it is the zero function. -/
@[fun_prop]
theorem differentiable_reidAiryB (k : Fin 3) (p : ℂ) :
    Differentiable ℂ fun z => reidAiryB k z p := by
  rcases lt_or_ge p.re 1 with hp | hp
  · exact fun z => (hasDerivAt_reidAiryB k z hp).differentiableAt
  · simp [reidAiryB_eq_zero_of_one_le_re k _ hp]

/-- For `Re p < 1`, the `n`-th derivative of `B_k(z, p)` in `z` is `B_k(z, p − n)`. -/
theorem iteratedDeriv_reidAiryB (n : ℕ) (k : Fin 3) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    iteratedDeriv n (fun z => reidAiryB k z p) z = reidAiryB k z (p - n) := by
  have h := iteratedDeriv_eq_of_derivative_tower (F := fun n z => reidAiryB k z (p - n))
    (fun n z => by
      have hn : (p - n).re < 1 := by
        rw [sub_re, natCast_re]
        linarith [n.cast_nonneg (α := ℝ)]
      simpa [sub_sub] using hasDerivAt_reidAiryB k z hn) n
  simpa using congrFun h z

/-- **The difference equation** of `B_k` (DLMF 9.13.32) for `Re p < 1`:
`B_k(z, p − 3) − z B_k(z, p − 1) + (p − 1) B_k(z, p) = 0`. -/
theorem reidAiryB_difference (k : Fin 3) (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    reidAiryB k z (p - 3) - z * reidAiryB k z (p - 1) + (p - 1) * reidAiryB k z p = 0 := by
  simp only [reidAiryB_eq_rayIntegral]
  exact rayIntegral_difference_zero k z hp

/-- **Reid's equation** for `B_k` (DLMF 9.13.31): `w = B_k(·, p)` solves
`w''' − z w' + (p − 1) w = 0`. For `Re p ≥ 1` it is the zero solution. -/
theorem reidAiryB_ode (k : Fin 3) (z p : ℂ) :
    iteratedDeriv 3 (fun z => reidAiryB k z p) z - z * deriv (fun z => reidAiryB k z p) z +
      (p - 1) * reidAiryB k z p = 0 := by
  rcases lt_or_ge p.re 1 with hp | hp
  · rw [iteratedDeriv_reidAiryB 3 k z hp, (hasDerivAt_reidAiryB k z hp).deriv]
    exact_mod_cast reidAiryB_difference k z hp
  · simp [reidAiryB_eq_zero_of_one_le_re k _ hp]

/-! ### Connection formulas -/

/-- **The connection formula** (DLMF 9.13.34): `A₁ + A₂ + A₃ + B₀ = 0` for integers `p`. -/
theorem reidAiry_connection_sum (z : ℂ) (p : ℤ) :
    reidAiryA 0 z p + reidAiryA 1 z p + reidAiryA 2 z p + reidAiryB0 z p = 0 := by
  have h1 := reidPath_add_reidPath z p (2 * π) (4 * π / 3) (2 * π / 3)
  have h2 := reidPath_add_reidPath z p (2 * π) (2 * π / 3) 0
  have h3 := rayIntegral_three z p 1
  rw [show cexp (-(p : ℂ) * (2 * π * I)) = 1 by exact_mod_cast exp_int_mul_two_pi_mul_I (-p),
    one_mul, rayIntegral_def, rayIntegral_def, rayAngle_three, rayAngle_zero] at h3
  rw [reidPath_def z p (2 * π) 0, h3,
    intervalIntegral.integral_symm] at h2
  rw [reidAiryA_zero, reidAiryA_one, reidAiryA_two, reidAiryB0_def]
  linear_combination (2 * π * I : ℂ)⁻¹ * (h1 + h2)

/-- The connection formula DLMF 9.13.35, for `Re p < 1`: `B₂ − B₃ = 2πi A₁`. -/
theorem reidAiryB_one_sub_reidAiryB_two (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    reidAiryB 1 z p - reidAiryB 2 z p = 2 * π * I * reidAiryA 0 z p := by
  have h := reidPath_eq_sub 2 1 z hp
  rw [rayAngle_one, rayAngle_two] at h
  rw [reidAiryA_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero, h, reidAiryB_eq_rayIntegral,
    reidAiryB_eq_rayIntegral]
  rfl

/-- The connection formula DLMF 9.13.36 for complex `p` with `Re p < 1`:
`B₃ − e^{−2πip} B₁ = 2πi A₂`. The factor is the change of `t^{−p}` between the rays `ph t = 0` and
`ph t = 2π`. -/
theorem reidAiryB_two_sub_cexp_mul_reidAiryB_zero (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    reidAiryB 2 z p - cexp (-p * (2 * π * I)) * reidAiryB 0 z p =
      2 * π * I * reidAiryA 1 z p := by
  have h := reidPath_eq_sub 3 2 z hp
  rw [rayAngle_two, rayAngle_three, rayIntegral_three] at h
  rw [reidAiryA_one, mul_inv_cancel_left₀ two_pi_I_ne_zero, h, reidAiryB_eq_rayIntegral,
    reidAiryB_eq_rayIntegral]
  rfl

/-- The connection formula DLMF 9.13.36, for integers `p ≤ 0`: `B₃ − B₁ = 2πi A₂`. -/
theorem reidAiryB_two_sub_reidAiryB_zero (z : ℂ) {p : ℤ} (hp : p ≤ 0) :
    reidAiryB 2 z p - reidAiryB 0 z p = 2 * π * I * reidAiryA 1 z p := by
  have hp' : (p : ℂ).re < 1 := by rw [intCast_re]; exact_mod_cast hp.trans_lt one_pos
  have h : cexp (-(p : ℂ) * (2 * π * I)) = 1 := by exact_mod_cast exp_int_mul_two_pi_mul_I (-p)
  simpa only [h, one_mul] using reidAiryB_two_sub_cexp_mul_reidAiryB_zero z hp'

/-- The connection formula DLMF 9.13.37, for `Re p < 1`: `B₁ − B₂ = 2πi A₃`. -/
theorem reidAiryB_zero_sub_reidAiryB_one (z : ℂ) {p : ℂ} (hp : p.re < 1) :
    reidAiryB 0 z p - reidAiryB 1 z p = 2 * π * I * reidAiryA 2 z p := by
  have h := reidPath_eq_sub 1 0 z hp
  rw [rayAngle_zero, rayAngle_one] at h
  rw [reidAiryA_two, mul_inv_cancel_left₀ two_pi_I_ne_zero, h, reidAiryB_eq_rayIntegral,
    reidAiryB_eq_rayIntegral]
  rfl

/-! ### The case `p = 0` -/

/-- `B₁(z, 0) = π Hi(z)` (DLMF 9.13.30). -/
theorem reidAiryB_zero_zero (z : ℂ) : reidAiryB 0 z 0 = π * scorerHi z := by
  rw [Complex.scorerHi_def, mul_inv_cancel_left₀ (ofReal_ne_zero.2 Real.pi_ne_zero),
    reidAiryB_eq_rayIntegral, rayIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [reidKernel_log_add _ z 0 hr, Real.rpow_ofNat]
  simp only [Fin.val_zero, Nat.cast_zero, rayAngle_zero, ofReal_zero, zero_mul, mul_zero, exp_zero,
    one_mul, mul_one, neg_zero, cpow_zero]
  push_cast
  ring_nf

/-- `A₁(z, 0) = Ai(z)` (DLMF 9.13.28). -/
theorem reidAiryA_zero_zero (z : ℂ) : reidAiryA 0 z 0 = airyAi z := by
  have h := reidAiryB_one_sub_reidAiryB_two z (p := 0) (by simp)
  rw [reidAiryB_eq_mul_reidAiryB_zero 1, reidAiryB_eq_mul_reidAiryB_zero 2, reidAiryB_zero_zero,
    reidAiryB_zero_zero] at h
  have e1 : cexp (2 * (1 : ℕ) * π * I / 3) = cexp (2 * π * I / 3) := by simp
  have e2 : cexp (2 * (2 : ℕ) * π * I / 3) = cexp (-(2 * π * I / 3)) := by
    rw [← exp_two_pi_mul_I_div_three_sq, ← exp_natCast_mul]
    push_cast
    ring_nf
  simp only [Fin.val_one, Fin.val_two, sub_zero, mul_one, e1, e2] at h
  rw [airyAi_eq_scorerHi_rotations, ← neg_exp_two_pi_mul_I_div_three,
    ← neg_exp_neg_two_pi_mul_I_div_three]
  refine mul_left_cancel₀ two_pi_I_ne_zero (h.symm.trans ?_)
  linear_combination (π : ℂ) * (cexp (2 * π * I / 3) * scorerHi (z * cexp (2 * π * I / 3)) -
    cexp (-(2 * π * I / 3)) * scorerHi (z * cexp (-(2 * π * I / 3)))) * I_sq

/-- `A₂(z, 0) = e^{2πi/3} Ai(z e^{2πi/3})` (DLMF 9.13.29). -/
theorem reidAiryA_one_zero (z : ℂ) :
    reidAiryA 1 z 0 = cexp (2 * π * I / 3) * airyAi (z * cexp (2 * π * I / 3)) := by
  rw [reidAiryA_one_eq, reidAiryA_zero_zero]
  ring_nf

/-- `A₃(z, 0) = e^{−2πi/3} Ai(z e^{−2πi/3})` (DLMF 9.13.29). -/
theorem reidAiryA_two_zero (z : ℂ) :
    reidAiryA 2 z 0 = cexp (-(2 * π * I / 3)) * airyAi (z * cexp (-(2 * π * I / 3))) := by
  rw [reidAiryA_two_eq, reidAiryA_zero_zero]
  ring_nf

/-- `B₀(z, 0) = 0` (DLMF 9.13.30). -/
@[simp]
theorem reidAiryB0_zero (z : ℂ) : reidAiryB0 z 0 = 0 :=
  reidAiryB0_of_nonpos z le_rfl

end TauCeti
