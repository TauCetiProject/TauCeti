/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Summability.Convolution
public import TauCeti.Analysis.Complex.Summability.KSummable
public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized.Basic
import Mathlib.Order.Filter.AtTopBot.Floor
import TauCeti.Analysis.Asymptotics.Gevrey.Watson
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RayIntegral
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Euler series

The Euler series `∑ (-1)ⁿ n! xⁿ⁺¹` diverges for every `x ≠ 0` and is a formal solution of the Euler
equation `x² y' + y = x`. This file sums it. Its Laplace integral
`∫ exp (-ξ/x) / (1 + ξ) dξ` along the ray of argument `θ ∈ (-π, π)` is a solution of the equation
for `Re (e^{iθ}/x) > 0` (`TauCeti.euler_rayLaplace_ode`), and neighbouring rays give analytic
continuations of each other. The exponential integral gives their continuation
`TauCeti.eulerSum` to the whole logarithmic plane. On the sector `|arg x| < 3π/2` the series is
Gevrey asymptotic of order `1` to it (`TauCeti.isGevreyAsymp_eulerSum`). Thus the Euler series
is `1`-summable in every direction `θ ∈ (-π, π)`. It is not `1`-summable in the direction `π`,
the direction of the pole `ξ = -1` (`TauCeti.euler_isKSummable`).

As in `TauCeti.logSector`, the coordinate is `ζ` with `x = exp ζ`, so that `x² d/dx = exp ζ d/dζ`.
The function `TauCeti.rayLaplace` is used at `z = -ζ`, that is at `exp z = 1/x`.

## Proof

Use `E₁(z) = Γ(0, z)` at `z = 1/x`. The large-argument expansion of the upper incomplete gamma
function gives the exact remainder. On the ray of argument `θ = (2/3) arg x`, the two cosine
factors in its bound coincide, giving `TauCeti.norm_eulerSum_sub_sum_le`.

A `1`-sum in the direction `π` would agree, by Watson's lemma, with `eulerSum` for `arg x` slightly
less than `3π/2` and with its translate by a turn about `0` for `arg x` slightly more than `π/2`.
This contradicts the jump `2πi exp(1/x)` given by `TauCeti.expIntegralELog_add_two_pi_I`.

## Main definitions

* `TauCeti.eulerCoeff`: the coefficients of the Euler series.
* `TauCeti.eulerSum`: its sum on the sector `|arg x| < 3π/2`.

## Main results

* `TauCeti.eulerSum_ode`: the Euler equation on the logarithmic plane.
* `TauCeti.euler_rayLaplace_ode`: the Euler equation for the Laplace integrals.
* `TauCeti.eulerSum_eq_rayLaplace`: the sum as a Laplace integral along any admissible ray.
* `TauCeti.norm_eulerSum_sub_sum_le`, `TauCeti.isGevreyAsymp_eulerSum`: the remainder.
* `TauCeti.euler_isKSummable`: the directions of `1`-summability.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Example 1.1.4, pp. 4–5, and
  Comments 5.1.5 and 5.1.9, pp. 137–138.
-/

public section

open Complex Filter Set
open scoped Nat Real Topology

namespace TauCeti

/-- The coefficients of the Euler series `∑ (-1)ⁿ n! xⁿ⁺¹` (Loday-Richaud, Example 1.1.4). -/
def eulerCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1) ^ (n - 1) * ((n - 1)! : ℂ)

/-- The coefficient formula at an arbitrary index. -/
theorem eulerCoeff_def (n : ℕ) :
    eulerCoeff n = if n = 0 then 0 else (-1) ^ (n - 1) * ((n - 1)! : ℂ) := (rfl)

/-- The Euler series has no constant term. -/
@[simp]
theorem eulerCoeff_zero : eulerCoeff 0 = 0 := by simp [eulerCoeff]

/-- The coefficient of `xⁿ⁺¹` in the Euler series is `(-1)ⁿ n!`. -/
@[simp]
theorem eulerCoeff_succ (n : ℕ) : eulerCoeff (n + 1) = (-1) ^ n * (n ! : ℂ) := by simp [eulerCoeff]

/-- The minor of the Euler series has alternating unit coefficients. -/
@[simp]
theorem minor_eulerCoeff (n : ℕ) : minor eulerCoeff n = (-1) ^ n := by
  rw [minor_def, eulerCoeff_succ, mul_div_cancel_right₀ _ (by positivity)]

/-- On the open unit disc, the Euler minor sums to the kernel of the ray integral. -/
theorem hasSum_minor_eulerCoeff {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    HasSum (fun n ↦ minor eulerCoeff n * ξ ^ n) (1 + ξ)⁻¹ := by
  simpa only [minor_eulerCoeff, ← mul_pow, neg_one_mul, sub_neg_eq_add] using
    (hasSum_geometric_of_norm_lt_one (show ‖-ξ‖ < 1 by simpa using hξ))

/-! ### The Euler sum and its differential equation -/

/-- The Euler sum continued to the logarithmic plane via the exponential integral
`exp(1/x) E₁(1/x)`, where `x = exp ζ`. -/
noncomputable def eulerSum (ζ : ℂ) : ℂ :=
  cexp (cexp (-ζ)) * expIntegralELog 1 (-ζ)

/-- The exponential integral formula for the Euler sum. -/
theorem eulerSum_def (ζ : ℂ) :
    eulerSum ζ = cexp (cexp (-ζ)) * expIntegralELog 1 (-ζ) := (rfl)

/-- The sum of the Euler series is the Laplace integral along every ray of argument
`θ ∈ (-π, π)` with `|arg x - θ| < π/2`. -/
theorem eulerSum_eq_rayLaplace {θ : ℝ} {ζ : ℂ} (hθ : |θ| < π) (hζ : |ζ.im - θ| < π / 2) :
    eulerSum ζ = rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ (-ζ) := by
  have hw : |(-ζ).im + θ| < π / 2 := by rwa [neg_im, neg_add_eq_sub, abs_sub_comm]
  rw [eulerSum_def, expIntegralELog_one_left, upperIncompleteGammaLog_eq_exp_mul_rayLaplace 0 hθ hw]
  simp [cpow_neg_one, ← mul_assoc, ← exp_add]

/-- The derivative of the continued Euler sum in logarithmic coordinates. -/
theorem hasDerivAt_eulerSum (ζ : ℂ) :
    HasDerivAt eulerSum (1 - cexp (-ζ) * eulerSum ζ) ζ := by
  have hd := (hasDerivAt_id' ζ).neg
  have hg := (hasDerivAt_upperIncompleteGammaLog 0 (-ζ)).comp ζ hd
  unfold eulerSum
  simp_rw [expIntegralELog_one_left]
  refine (hd.cexp.cexp.mul hg).congr_deriv ?_
  simp only [Function.comp_apply, Pi.neg_apply]
  simp only [zero_mul, zero_sub, exp_neg (cexp (-ζ))]
  have := exp_ne_zero (cexp (-ζ))
  field_simp
  ring

/-- The derivative of the Euler sum as a function on the logarithmic plane. -/
@[simp] theorem deriv_eulerSum : deriv eulerSum = fun ζ ↦ 1 - cexp (-ζ) * eulerSum ζ :=
  funext fun ζ ↦ (hasDerivAt_eulerSum ζ).deriv

/-- The Euler sum is holomorphic on the entire logarithmic plane. -/
theorem differentiable_eulerSum : Differentiable ℂ eulerSum :=
  fun ζ ↦ (hasDerivAt_eulerSum ζ).differentiableAt

/-- The Euler sum satisfies `x² y' + y = x` in the coordinate `x = exp ζ`. -/
theorem eulerSum_ode (ζ : ℂ) : eulerSum ζ + cexp ζ * deriv eulerSum ζ = cexp ζ := by
  rw [(hasDerivAt_eulerSum ζ).deriv, mul_sub, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero]
  ring

/-- **The Euler equation** (Loday-Richaud, Example 1.1.4): the Laplace integral `y` of `1/(1 + ξ)`
along the ray of argument `θ ∈ (-π, π)` solves `x² y' + y = x`, written at `exp z = 1/x` as
`y - e^{-z} dy/dz = e^{-z}`. -/
theorem euler_rayLaplace_ode {θ : ℝ} {z : ℂ}
    (hθ : θ ∈ Ioo (-π) π) (hz : 0 < (cexp (z + θ * I)).re) :
    rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ z - cexp (-z) * deriv (rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ) z =
      cexp (-z) := by
  -- Shift to the principal strip without changing the exponential in the integral.
  let c := log (cexp (z + θ * I)) - (z + θ * I)
  have hc : cexp c = 1 := by
    unfold c
    rw [exp_sub, exp_log (exp_ne_zero _), div_self (exp_ne_zero _)]
  have hs : |(z + c).im + θ| < π / 2 := by
    rw [show (z + c).im + θ = (cexp (z + θ * I)).arg by simp [c, log_im]; ring]
    exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have heq : rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ =ᶠ[𝓝 z] fun u ↦ eulerSum (-(u + c)) := by
    have hu : ∀ᶠ u : ℂ in 𝓝 z, |(u + c).im + θ| < π / 2 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hs
    filter_upwards [hu] with u hu
    rw [eulerSum_eq_rayLaplace (abs_lt.2 hθ) (by rwa [neg_im, ← neg_add', abs_neg])]
    simp only [neg_neg, rayLaplace_def, exp_add, hc, mul_one]
  have hd := (hasDerivAt_eulerSum (-(z + c))).comp z ((hasDerivAt_id' z).add_const c).neg
  simp only [Function.comp_def, Pi.neg_apply] at hd
  rw [heq.eq_of_nhds, heq.deriv_eq, hd.deriv]
  simp only [neg_neg, exp_add, hc, mul_one, exp_neg]
  have := exp_ne_zero z
  field_simp
  ring

/-! ### Remainder estimates -/

/-- The exact remainder of the Euler sum, in terms of the upper incomplete gamma function. -/
theorem eulerSum_sub_sum (ζ : ℂ) (n : ℕ) :
    eulerSum ζ - ∑ k ∈ Finset.range (n + 1), cexp (k * ζ) • eulerCoeff k =
      cexp ζ ^ (n + 1) * ((-1) ^ n * (n ! : ℂ)) *
        (cexp (-(((n : ℂ) + 1) * ζ) + cexp (-ζ)) * upperIncompleteGammaLog (-n) (-ζ)) := by
  have h := exp_mul_upperIncompleteGammaLog_eq_sum_add 0 (-ζ) n
  simp only [zero_sub, sub_zero, one_mul, descPochhammer_eval_neg, ascPochhammer_eval_one,
    mul_neg, neg_neg, exp_natCast_mul] at h
  have he : cexp (cexp (-ζ)) = cexp ζ * cexp (-ζ + cexp (-ζ)) := by
    rw [← exp_add, add_neg_cancel_left]
  have hsum : eulerSum ζ = cexp ζ *
      (cexp (-ζ + cexp (-ζ)) * upperIncompleteGammaLog 0 (-ζ)) := by
    rw [eulerSum_def, expIntegralELog_one_left, he, mul_assoc]
  simp only [Finset.sum_range_succ', eulerCoeff_zero, smul_zero, add_zero]
  rw [sub_eq_iff_eq_add', hsum, h, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eulerCoeff_succ, smul_eq_mul, exp_natCast_mul, pow_succ]
    ring
  · rw [sub_neg_eq_add, add_comm (1 : ℂ) n, pow_succ (cexp ζ) n]
    ring

/-- The remainder of `eulerSum` after `n + 1` terms. -/
theorem norm_eulerSum_sub_sum_le {ζ : ℂ} (hζ : |ζ.im| < 3 * π / 2) (n : ℕ) :
    ‖eulerSum ζ - ∑ k ∈ Finset.range (n + 1), cexp (k * ζ) • eulerCoeff k‖ ≤
      n ! * (Real.cos (ζ.im / 3))⁻¹ ^ (n + 2) * Real.exp ζ.re ^ (n + 1) := by
  have h := abs_lt.1 hζ
  have hθ : |2 / 3 * ζ.im| < π := by rw [abs_lt]; constructor <;> linarith
  have hc : 0 < Real.cos (ζ.im / 3) :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have hb := norm_exp_mul_upperIncompleteGammaLog_le (a := -(n : ℂ)) (w := -ζ)
    (by simp; linarith) hθ (by rw [neg_im, abs_lt]; constructor <;> linarith)
  have hangle : (-ζ).im + 2 / 3 * ζ.im = -(ζ.im / 3) := by rw [neg_im]; ring
  have hexp : (1 - -(n : ℂ)) * -ζ = -(((n : ℂ) + 1) * ζ) := by ring
  rw [hexp, show 2 / 3 * ζ.im / 2 = ζ.im / 3 by ring, hangle, Real.cos_neg] at hb
  have hp : Real.cos (ζ.im / 3) ^ (-(n : ℝ) - 1) / Real.cos (ζ.im / 3) =
      (Real.cos (ζ.im / 3))⁻¹ ^ (n + 2) := by
    rw [← neg_add', Real.rpow_neg hc.le, Real.rpow_add_one hc.ne', Real.rpow_natCast]
    simp only [div_eq_mul_inv, mul_inv, inv_pow, pow_succ]
  have hbound : ‖cexp (-(((n : ℂ) + 1) * ζ) + cexp (-ζ)) * upperIncompleteGammaLog (-n) (-ζ)‖ ≤
      (Real.cos (ζ.im / 3))⁻¹ ^ (n + 2) := by simpa [hp] using hb
  rw [eulerSum_sub_sum, norm_mul]
  have hfactor : ‖cexp ζ ^ (n + 1) * ((-1) ^ n * (n ! : ℂ))‖ =
      Real.exp ζ.re ^ (n + 1) * (n ! : ℝ) := by simp [norm_exp]
  rw [hfactor]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  ring

/-- **The Euler series is Gevrey asymptotic of order `1` to its sum** on the sector
`|arg x| < 3π/2`, for every radius. -/
theorem isGevreyAsymp_eulerSum (ρ : ℝ) :
    IsGevreyAsymp 1 eulerCoeff eulerSum (-(3 * π / 2)) (3 * π / 2) ρ := by
  refine isGevreyAsymp_iff.2 ⟨differentiable_eulerSum.differentiableOn,
    fun α' β' ρ' hα hβ hρ' _ ↦ ?_⟩
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_cos_mul_sub_sector_bisector (k := 1 / 3)
    (by apply le_of_eq; ring) hα hβ
  set A := c⁻¹
  have hA : 0 < A := inv_pos.2 hc
  refine ⟨A * (1 + A * ρ'), A, fun N ζ hre him ↦ ?_⟩
  have hle : c ≤ Real.cos (ζ.im / 3) := by
    simpa only [neg_add_cancel, zero_div, zero_sub, mul_neg, Real.cos_neg, one_div,
      inv_mul_eq_div] using (hbound ζ.im him).2
  have hcos : (Real.cos (ζ.im / 3))⁻¹ ≤ A := inv_anti₀ hc hle
  have hcos0 := inv_nonneg.2 (hc.le.trans hle)
  have hx : Real.exp ζ.re ≤ ρ' := (Real.le_log_iff_exp_le hρ').1 hre
  have hb := norm_eulerSum_sub_sum_le (abs_lt.2 ⟨hα.trans_le him.1, him.2.trans_lt hβ⟩)
  rw [Real.exp_natCast_mul, Real.rpow_one]
  cases N with
  | zero =>
    have h0 : ‖eulerSum ζ‖ ≤ (Real.cos (ζ.im / 3))⁻¹ ^ 2 * Real.exp ζ.re := by
      simpa [Finset.sum_range_one] using hb 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    calc ‖eulerSum ζ‖ ≤ A ^ 2 * ρ' := h0.trans (by gcongr)
      _ ≤ A * (1 + A * ρ') := by nlinarith
  | succ n =>
    calc _ ≤ (n ! : ℝ) * A ^ (n + 2) * Real.exp ζ.re ^ (n + 1) := (hb n).trans (by gcongr)
      _ ≤ ((n + 1)! : ℝ) * A ^ (n + 2) * Real.exp ζ.re ^ (n + 1) := by
        gcongr
        exact n.le_succ
      _ = A * 1 * A ^ (n + 1) * ((n + 1)! : ℝ) * Real.exp ζ.re ^ (n + 1) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

/-! ### Summability -/

/-- The shifted coefficients have norm `n!`, ruling out every Gevrey order below one. -/
theorem not_isGevrey_eulerCoeff {s : ℝ} (hs : s < 1) : ¬ IsGevrey s eulerCoeff := by
  intro h
  obtain ⟨C, A, hC, hA, hbound⟩ := h.succ.exists_nonneg_one_le
  have ht := sub_pos.mpr hs
  obtain ⟨n, hn⟩ := (FloorSemiring.eventually_mul_pow_lt_factorial_sub
    (C ^ (1 - s)⁻¹) (A ^ (1 - s)⁻¹) 0).exists
  have hfac : (n ! : ℝ) ^ (1 - s) ≤ C * A ^ n := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_le_iff₀ (by positivity)]
    simpa using hbound n
  apply hn.not_ge
  rw [Nat.sub_zero, Real.rpow_pow_comm (by positivity), ← Real.mul_rpow hC (by positivity)]
  simpa only [Real.rpow_rpow_inv (Nat.cast_nonneg (n !)) ht.ne'] using
    Real.rpow_le_rpow (by positivity) hfac (inv_pos.mpr ht).le

/-- The Euler series is `1`-summable in every direction `θ ∈ (-π, π)`, with sum `eulerSum`. -/
theorem isKSumOn_eulerSum {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    IsKSumOn 1 (θ - π / 2) (θ + π / 2) eulerCoeff eulerSum :=
  IsGevreyAsymp.isKSumOn (ρ := 1) (by simpa using isGevreyAsymp_eulerSum 1) (le_of_eq (by ring))
    (by linarith [hθ.1]) (by linarith [hθ.2]) one_pos

/-- The exact Gevrey orders of the Euler series. In particular, order zero is excluded. -/
@[simp] theorem isGevrey_eulerCoeff_iff {s : ℝ} : IsGevrey s eulerCoeff ↔ 1 ≤ s := by
  refine ⟨fun h ↦ le_of_not_gt fun hs ↦ not_isGevrey_eulerCoeff hs h, fun hs ↦ ?_⟩
  have h := isKSumOn_eulerSum (θ := 0) ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  exact (h.isGevrey zero_le_one).mono (by simpa using hs)

/-- The jump of the Euler sum under a clockwise full turn on the logarithmic plane. -/
theorem eulerSum_sub_eulerSum_sub_two_pi_mul_I (ζ : ℂ) :
    eulerSum ζ - eulerSum (ζ - 2 * π * I) = 2 * π * I * cexp (cexp (-ζ)) := by
  have hturn : -(ζ - 2 * π * I) = -ζ + 2 * π * I := by ring
  simp [eulerSum_def, hturn, exp_periodic (-ζ), expIntegralELog_add_two_pi_I]
  ring

/-- The Euler series is not `1`-summable in the direction `π`: its sums on the two sides of the
negative real axis would agree, contradicting the nonzero jump of the exponential integral. -/
theorem not_isKSummable_eulerCoeff_pi : ¬ IsKSummable 1 π eulerCoeff := by
  intro h
  obtain ⟨f, hf⟩ := isKSummableOn_iff.1 (isKSummable_iff.1 h)
  obtain ⟨α', β', ρ, hα, hβ, hρ, hf⟩ := hf.exists_isGevreyAsymp
  have hπ := Real.pi_pos
  replace hα : α' < π / 2 := by linarith
  replace hβ : 3 * π / 2 < β' := by linarith
  have hE : IsGevreyAsymp (1 / 1) eulerCoeff eulerSum (-(3 * π / 2)) (3 * π / 2) ρ := by
    simpa using isGevreyAsymp_eulerSum ρ
  have h₁ : EqOn f eulerSum (logSector (max α' (-(3 * π / 2))) (3 * π / 2) ρ) := by
    have : max α' (-(3 * π / 2)) < π / 2 := max_lt hα (by linarith)
    exact isGevreyAsymp_unique (by linarith) hρ
      (hf.mono_logSector (le_max_left _ _) hβ.le hρ le_rfl)
      (hE.mono_logSector (le_max_right _ _) le_rfl hρ le_rfl)
  have h₂ : EqOn f (fun ζ ↦ eulerSum (ζ - 2 * π * I))
      (logSector (π / 2) (min β' (3 * π / 2 + 2 * π)) ρ) := by
    have : 3 * π / 2 < min β' (3 * π / 2 + 2 * π) := lt_min hβ (by linarith)
    exact isGevreyAsymp_unique (by linarith) hρ
      (hf.mono_logSector hα.le (min_le_left _ _) hρ le_rfl)
      (hE.comp_sub_two_pi_mul_I.mono_logSector (by linarith) (min_le_right _ _) hρ le_rfl)
  let ζ : ℂ := ⟨Real.log ρ - 1, π⟩
  have hre : ζ.re < Real.log ρ := sub_lt_self _ one_pos
  have : ζ.im = π := rfl
  have he := (h₁ (x := ζ) (mem_logSector.2 ⟨hre, max_lt (by linarith) (by linarith),
    by linarith⟩)).symm.trans (h₂ (mem_logSector.2 ⟨hre, by linarith,
      lt_min (by linarith) (by linarith)⟩))
  have hjump := eulerSum_sub_eulerSum_sub_two_pi_mul_I ζ
  rw [sub_eq_zero.mpr he] at hjump
  simp [Real.pi_ne_zero] at hjump

/-- **Summability of the Euler series** (Loday-Richaud, Example 1.1.4 and Comments 5.1.5 and 5.1.9):
it is `1`-summable in every direction of `(-π, π)` and not in the direction `π`. -/
theorem euler_isKSummable :
    (∀ θ ∈ Ioo (-π) π, IsKSummable 1 θ eulerCoeff) ∧ ¬ IsKSummable 1 π eulerCoeff :=
  ⟨fun _ hθ ↦ isKSummable_iff.2 (by simpa only [mul_one] using
    (isKSumOn_eulerSum hθ).isKSummableOn), not_isKSummable_eulerCoeff_pi⟩

end TauCeti
