/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Summability.KSummable
public import TauCeti.Analysis.LaplaceTransform.Ray
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Asymptotics.Gevrey.Monodromy
import TauCeti.Analysis.Asymptotics.Gevrey.Watson
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Euler series

The Euler series `∑ (-1)ⁿ n! xⁿ⁺¹` diverges for every `x ≠ 0` and is a formal solution of the Euler
equation `x² y' + y = x`. This file sums it. Its Laplace integral
`∫ exp (-ξ/x) / (1 + ξ) dξ` along the ray of argument `θ ∈ (-π, π)` is a solution of the equation
for `Re (e^{iθ}/x) > 0` (`TauCeti.euler_rayLaplace_ode`), and neighbouring rays give analytic
continuations of each other. Together they define one function `TauCeti.eulerSum` on the sector
`|arg x| < 3π/2` of the Riemann surface of the logarithm, and the series is Gevrey asymptotic of
order `1` to it there (`TauCeti.isGevreyAsymp_eulerSum`). So the Euler series is `1`-summable in
every direction `θ ∈ (-π, π)`. It is not `1`-summable in the direction `π`, the direction of the
pole `ξ = -1` (`TauCeti.euler_isKSummable`).

As in `TauCeti.logSector`, the coordinate is `ζ` with `x = exp ζ`, so that `x² d/dx = exp ζ d/dζ`.
The function `TauCeti.rayLaplace` is used at `z = -ζ`, that is at `exp z = 1/x`.

## Proof

The remainder after `n` terms of the geometric series for `1/(1 + ξ)` is `(-ξ)ⁿ/(1 + ξ)`, and
`|1 + ξ| ≥ cos (θ/2)` on the ray of argument `θ`. This gives the explicit bound
`TauCeti.norm_rayLaplace_one_add_inv_sub_sum_le` for the remainder of the Euler series. At `x` use
the ray of argument `θ = (2/3) arg x`: then `|θ| < π` and `|arg x - θ| < π/2` hold exactly for
`|arg x| < 3π/2`, and both constants in the bound become powers of `cos (arg x / 3)`.

A `1`-sum in the direction `π` would agree, by Watson's lemma, with `eulerSum` for `arg x` slightly
less than `3π/2` and with its translate by a turn about `0` for `arg x` slightly more than `π/2`.
Then `eulerSum` would be single-valued on its sector, and the series would converge
(`TauCeti.IsGevreyAsymp.isGevrey_zero_of_add_two_pi_mul_I`). The Stokes jump across the negative
real axis is not computed.

## Main definitions

* `TauCeti.eulerCoeff`: the coefficients of the Euler series.
* `TauCeti.eulerSum`: its sum on the sector `|arg x| < 3π/2`.

## Main results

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

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace TauCeti

/-- The coefficients of the Euler series `∑ (-1)ⁿ n! xⁿ⁺¹` (Loday-Richaud, Example 1.1.4). -/
def eulerCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1) ^ (n - 1) * ((n - 1)! : ℂ)

/-- The Euler series has no constant term. -/
@[simp]
theorem eulerCoeff_zero : eulerCoeff 0 = 0 := by simp [eulerCoeff]

/-- The coefficient of `xⁿ⁺¹` in the Euler series is `(-1)ⁿ n!`. -/
@[simp]
theorem eulerCoeff_succ (n : ℕ) : eulerCoeff (n + 1) = (-1) ^ n * (n ! : ℂ) := by simp [eulerCoeff]

/-- The coefficient of `xⁿ⁺¹` in the Euler series has modulus `n!`. -/
theorem norm_eulerCoeff_succ (n : ℕ) : ‖eulerCoeff (n + 1)‖ = n ! := by simp

/-! ### The Laplace integral of `1 / (1 + ξ)` -/

section Ray

variable {θ : ℝ} {z : ℂ}

/-- On the ray of argument `θ`, `|1 + ξ|` is at least `|cos (θ / 2)|`. -/
private theorem abs_cos_half_le_norm_one_add_mul_cexp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    |Real.cos (θ / 2)| ≤ ‖1 + r * cexp (θ * I)‖ := by
  have h : (cexp ((-(θ / 2) : ℝ) * I) * (1 + r * cexp (θ * I))).re =
      (1 + r) * Real.cos (θ / 2) := by
    rw [mul_add, mul_one, mul_left_comm, ← Complex.exp_add,
      show ((-(θ / 2) : ℝ) : ℂ) * I + θ * I = (θ / 2 : ℝ) * I by push_cast; ring,
      add_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  calc |Real.cos (θ / 2)| ≤ (1 + r) * |Real.cos (θ / 2)| :=
        le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ = |(1 + r) * Real.cos (θ / 2)| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
    _ ≤ ‖cexp ((-(θ / 2) : ℝ) * I) * (1 + r * cexp (θ * I))‖ := h ▸ abs_re_le_norm _
    _ = ‖1 + r * cexp (θ * I)‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem cos_half_le_norm_one_add_mul_cexp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    Real.cos (θ / 2) ≤ ‖1 + r * cexp (θ * I)‖ :=
  (le_abs_self _).trans (abs_cos_half_le_norm_one_add_mul_cexp hr θ)

private theorem cos_half_pos (hθ : |θ| < π) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [abs_lt.1 hθ])

private theorem one_add_mul_cexp_ne_zero {r : ℝ} (hr : 0 ≤ r) (hθ : |θ| < π) :
    1 + r * cexp (θ * I) ≠ 0 :=
  norm_pos_iff.1 ((cos_half_pos hθ).trans_le (cos_half_le_norm_one_add_mul_cexp hr θ))

/-- The Laplace integral of a monomial along a ray. -/
private theorem hasLaplace_neg_mul_cexp_pow {w : ℂ} (hw : 0 < w.re) (θ : ℝ) (n : ℕ) :
    HasLaplace (fun r : ℝ ↦ (-(r * cexp (θ * I))) ^ n) w
      ((-cexp (θ * I)) ^ n * (n ! / w ^ (n + 1))) := by
  refine ((hasLaplace_pow n hw).const_smul ((-cexp (θ * I)) ^ n)).congr_ae (.of_forall fun r ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_pow]
  ring

/-- The remainder integrand, with its bound. -/
private theorem norm_remainder_le (hθ : |θ| < π) (w : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖cexp (-w * r) • ((-(r * cexp (θ * I))) ^ n * (1 + r * cexp (θ * I))⁻¹)‖ ≤
      (Real.cos (θ / 2))⁻¹ * (r ^ n * Real.exp (-(w.re * r))) := by
  have hc := cos_half_pos hθ
  rw [norm_smul, norm_mul, norm_inv, norm_pow, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_of_nonneg hr.le, Complex.norm_exp, mul_comm _ (‖_‖⁻¹), mul_left_comm]
  simp only [neg_mul, neg_re, re_mul_ofReal]
  rw [mul_comm (r ^ n)]
  gcongr
  exact cos_half_le_norm_one_add_mul_cexp hr.le θ

private theorem integrable_remainder (hθ : |θ| < π) {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    Integrable (fun r : ℝ ↦ cexp (-w * r) •
      ((-(r * cexp (θ * I))) ^ n * (1 + r * cexp (θ * I))⁻¹)) (volume.restrict (Ioi 0)) := by
  refine Integrable.mono'
    ((integrableOn_pow_mul_exp_neg_mul_Ioi n hw).const_mul (Real.cos (θ / 2))⁻¹) ?_
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ norm_remainder_le hθ w n hr)
  refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_Ioi
  have h := one_add_mul_cexp_ne_zero (le_of_lt hr) hθ
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h))

private theorem cexp_mul_pow_div (θ : ℝ) (z : ℂ) (n : ℕ) (c : ℂ) :
    cexp (θ * I) * ((-cexp (θ * I)) ^ n * (c / cexp (z + θ * I) ^ (n + 1))) =
      (-1) ^ n * c * cexp (-((n + 1) * z)) := by
  rw [Complex.exp_add, mul_pow, neg_pow (cexp (θ * I)), Complex.exp_neg,
    show ((n : ℂ) + 1) * z = ((n + 1 : ℕ) : ℂ) * z by push_cast; ring, Complex.exp_natCast_mul]
  field_simp [Complex.exp_ne_zero]
  ring

/-- **The remainder in the Euler series**: the Laplace integral of `1/(1 + ξ)` minus the first `n`
terms of the series, at `exp z = 1/x`, is the Laplace integral of `(-ξ)ⁿ/(1 + ξ)`. -/
theorem rayLaplace_one_add_inv_sub_sum (hθ : |θ| < π) (hz : 0 < (cexp (z + θ * I)).re) (n : ℕ) :
    rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ z -
        ∑ k ∈ Finset.range n, (-1) ^ k * (k ! : ℂ) * cexp (-((k + 1) * z)) =
      rayLaplace (fun ξ ↦ (-ξ) ^ n * (1 + ξ)⁻¹) θ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, sub_eq_iff_eq_add, ← cexp_mul_pow_div θ]
    have h0 := (integrable_remainder hθ hz (n + 1)).hasLaplace.add
      (hasLaplace_neg_mul_cexp_pow hz θ n)
    have h1 := h0.congr_ae (g := fun r : ℝ ↦
      (-(r * cexp (θ * I))) ^ n * (1 + r * cexp (θ * I))⁻¹) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have h := one_add_mul_cexp_ne_zero (le_of_lt hr) hθ
        simp only [Pi.add_apply]
        field_simp
        ring)
    simp only [rayLaplace_def, smul_eq_mul]
    simp only [← neg_mul (cexp (z + θ * I))]
    rw [← mul_add]
    congr 1
    exact h1.integral_eq

/-- **Explicit bound for the remainder in the Euler series**: after `n` terms it is at most
`n! / (cos (θ/2) (Re (e^{iθ}/x))ⁿ⁺¹)` at `exp z = 1/x`. -/
theorem norm_rayLaplace_one_add_inv_sub_sum_le (hθ : |θ| < π) (hz : 0 < (cexp (z + θ * I)).re)
    (n : ℕ) :
    ‖rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ z -
        ∑ k ∈ Finset.range n, (-1) ^ k * (k ! : ℂ) * cexp (-((k + 1) * z))‖ ≤
      n ! / (Real.cos (θ / 2) * (cexp (z + θ * I)).re ^ (n + 1)) := by
  rw [rayLaplace_one_add_inv_sub_sum hθ hz, rayLaplace_def, norm_smul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_integral_le_of_norm_le ((integrableOn_pow_mul_exp_neg_mul_Ioi n hz).const_mul
    (Real.cos (θ / 2))⁻¹) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)).trans_eq ?_
  · simpa only [neg_mul] using norm_remainder_le hθ (cexp (z + θ * I)) n hr
  · rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi n hz]
    field_simp

/-- **The Euler equation** (Loday-Richaud, Example 1.1.4): the Laplace integral `y` of `1/(1 + ξ)`
along the ray of argument `θ ∈ (-π, π)` solves `x² y' + y = x`, written at `exp z = 1/x` as
`y - e^{-z} dy/dz = e^{-z}`. -/
theorem euler_rayLaplace_ode (hθ : θ ∈ Ioo (-π) π) (hz : 0 < (cexp (z + θ * I)).re) :
    rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ z - cexp (-z) * deriv (rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ) z =
      cexp (-z) := by
  have hθ' : |θ| < π := abs_lt.2 hθ
  set w := cexp (z + θ * I) with hw
  let J (w : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), cexp (-w * r) • (1 + r * cexp (θ * I))⁻¹
  have hL {w : ℂ} (hw : 0 < w.re) : HasLaplace (fun r : ℝ ↦ (1 + r * cexp (θ * I))⁻¹) w (J w) :=
    HasLaplace.intro (by simpa only [pow_zero, one_mul] using integrable_remainder hθ' hw 0) rfl
  have hJ1 := (integrable_remainder hθ' hz 1).hasLaplace.const_smul (cexp (-(θ * I)))
  have hJ : HasDerivAt J _ w := hasDerivAt_of_hasLaplace
    ((continuous_re.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ h ↦ hL h)
    (hJ1.congr_ae (.of_forall fun r ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, pow_one, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]))
  have hE : rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ = fun z ↦ cexp (θ * I) * J (cexp (z + θ * I)) := by
    funext z
    simp only [rayLaplace_def, J, smul_eq_mul, neg_mul]
  have hEd : HasDerivAt (fun z ↦ cexp (θ * I) * J (cexp (z + θ * I))) _ z :=
    (hJ.comp z ((hasDerivAt_id z).add_const (θ * I)).cexp).const_mul (cexp (θ * I))
  have hrem := rayLaplace_one_add_inv_sub_sum hθ' hz 1
  have h1 : cexp (-z) * w = cexp (θ * I) := by rw [hw, ← Complex.exp_add]; ring_nf
  have h2 : cexp (θ * I) * cexp (-(θ * I)) = 1 := by rw [← Complex.exp_add]; simp
  simp only [rayLaplace_def, smul_eq_mul, ← hw, ← neg_mul w] at hrem
  rw [hE, hEd.deriv]
  simp only [J, smul_eq_mul, id_eq, ← hw]
  rw [Finset.sum_range_one] at hrem
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add] at hrem
  set R := ∫ r in Ioi (0 : ℝ), cexp (-w * r) *
    ((-(r * cexp (θ * I))) ^ 1 * (1 + r * cexp (θ * I))⁻¹)
  linear_combination hrem - cexp (θ * I) * cexp (-(θ * I)) * R * h1 - cexp (θ * I) * R * h2

end Ray

/-! ### The sum of the Euler series -/

/-- The sum of the Euler series on the sector `|arg x| < 3π/2`, in the coordinate `x = exp ζ`: the
Laplace integral `∫ exp (-ξ/x) / (1 + ξ) dξ` along the ray of argument `(2/3) arg x`. Every other
ray of argument `θ ∈ (-π, π)` with `|arg x - θ| < π/2` gives the same value
(`TauCeti.eulerSum_eq_rayLaplace`). -/
noncomputable def eulerSum (ζ : ℂ) : ℂ :=
  rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) (2 / 3 * ζ.im) (-ζ)

/-- Unfolding lemma for `eulerSum`. -/
theorem eulerSum_def (ζ : ℂ) :
    eulerSum ζ = rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) (2 / 3 * ζ.im) (-ζ) := by
  rw [eulerSum]

private theorem kernel_eq :
    (fun ξ : ℂ ↦ (1 + ξ)⁻¹) = fun ξ ↦ ξ ^ ((1 : ℂ) - 1) * (1 + ξ) ^ (-1 : ℂ) :=
  funext fun ξ ↦ by simp [cpow_neg_one]

/-- The sum of the Euler series is the Laplace integral along every ray of argument
`θ ∈ (-π, π)` with `|arg x - θ| < π/2`. -/
theorem eulerSum_eq_rayLaplace {θ : ℝ} {ζ : ℂ} (hθ : |θ| < π) (hζ : |ζ.im - θ| < π / 2) :
    eulerSum ζ = rayLaplace (fun ξ ↦ (1 + ξ)⁻¹) θ (-ζ) := by
  rw [eulerSum_def, kernel_eq]
  have h1 := abs_lt.1 hθ
  have h2 := abs_lt.1 hζ
  refine eqOn_rayLaplace_cpow_mul_one_add_cpow 1 (-1) ?_ hθ ⟨?_, ?_⟩ <;>
  · rw [abs_lt]
    constructor <;> linarith [neg_im ζ]

/-- The sum of the Euler series is holomorphic on the sector `|arg x| < 3π/2`. -/
theorem differentiableOn_eulerSum :
    DifferentiableOn ℂ eulerSum {ζ | |ζ.im| < 3 * π / 2} := by
  intro ζ hζ
  have hζ' := abs_lt.1 (show |ζ.im| < 3 * π / 2 from hζ)
  have hθ : |2 / 3 * ζ.im| < π := by rw [abs_lt]; constructor <;> linarith
  have hd := (differentiableOn_rayLaplace_cpow_mul_one_add_cpow 1 (-1)
    (2 / 3 * ζ.im)).differentiableAt (x := -ζ) ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by rw [mem_ofPred_eq, neg_im, abs_lt]; constructor <;> linarith))
  rw [← kernel_eq] at hd
  refine ((hd.comp ζ differentiableAt_id.neg).congr_of_eventuallyEq ?_).differentiableWithinAt
  have hnhds : ∀ᶠ y : ℂ in 𝓝 ζ, |y.im - 2 / 3 * ζ.im| < π / 2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by rw [mem_ofPred_eq, abs_lt]; constructor <;> linarith)
  exact hnhds.mono fun y hy ↦ eulerSum_eq_rayLaplace hθ hy

private theorem sum_range_succ_exp_smul_eulerCoeff (ζ : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), cexp (k * ζ) • eulerCoeff k =
      ∑ k ∈ Finset.range n, (-1) ^ k * (k ! : ℂ) * cexp (-((k + 1) * -ζ)) := by
  rw [Finset.sum_range_succ', eulerCoeff_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eulerCoeff_succ, smul_eq_mul, mul_neg, neg_neg, mul_comm]
  push_cast
  rfl

/-- The remainder of `eulerSum` after `n + 1` terms. -/
theorem norm_eulerSum_sub_sum_le {ζ : ℂ} (hζ : |ζ.im| < 3 * π / 2) (n : ℕ) :
    ‖eulerSum ζ - ∑ k ∈ Finset.range (n + 1), cexp (k * ζ) • eulerCoeff k‖ ≤
      n ! * (Real.cos (ζ.im / 3))⁻¹ ^ (n + 2) * Real.exp ζ.re ^ (n + 1) := by
  have h := abs_lt.1 hζ
  have hθ : |2 / 3 * ζ.im| < π := by rw [abs_lt]; constructor <;> linarith
  have hc : 0 < Real.cos (ζ.im / 3) :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have hre : (cexp (-ζ + (2 / 3 * ζ.im : ℝ) * I)).re = (Real.exp ζ.re)⁻¹ * Real.cos (ζ.im / 3) := by
    rw [exp_re, ← Real.exp_neg, ← Real.cos_neg (ζ.im / 3)]
    congr 2
    · simp
    · simp
      ring
  have hb := norm_rayLaplace_one_add_inv_sub_sum_le hθ (z := -ζ) (by rw [hre]; positivity) n
  rw [eulerSum_def, sum_range_succ_exp_smul_eulerCoeff]
  refine hb.trans_eq ?_
  rw [hre, show 2 / 3 * ζ.im / 2 = ζ.im / 3 by ring]
  rw [mul_pow, inv_pow, inv_pow]
  have := Real.exp_pos ζ.re
  field_simp
  ring

/-- **The Euler series is Gevrey asymptotic of order `1` to its sum** on the sector
`|arg x| < 3π/2`, for every radius. -/
theorem isGevreyAsymp_eulerSum (ρ : ℝ) :
    IsGevreyAsymp 1 eulerCoeff eulerSum (-(3 * π / 2)) (3 * π / 2) ρ := by
  refine isGevreyAsymp_iff.2 ⟨differentiableOn_eulerSum.mono fun ζ hζ ↦
    abs_lt.2 (mem_logSector.1 hζ).2, fun α' β' ρ' hα hβ hρ' _ ↦ ?_⟩
  have hπ := Real.pi_pos
  rcases lt_or_ge β' α' with hαβ | hαβ
  · exact ⟨0, 0, fun N ζ _ h ↦ absurd (h.1.trans h.2) hαβ.not_ge⟩
  set M := max |α'| |β'|
  have hM : M < 3 * π / 2 :=
    max_lt (abs_lt.2 ⟨hα, hαβ.trans_lt hβ⟩) (abs_lt.2 ⟨hα.trans_le hαβ, hβ⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hc : 0 < Real.cos (M / 3) := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  set A := (Real.cos (M / 3))⁻¹
  have hA : 0 < A := inv_pos.2 hc
  refine ⟨A * (1 + A * ρ'), A, fun N ζ hre him ↦ ?_⟩
  have hζM : |ζ.im| ≤ M := abs_le_max_abs_abs him.1 him.2
  have hcos : (Real.cos (ζ.im / 3))⁻¹ ≤ A := by
    refine inv_anti₀ hc ?_
    rw [← Real.cos_abs (ζ.im / 3), abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hcos0 : 0 ≤ (Real.cos (ζ.im / 3))⁻¹ := inv_nonneg.2 (Real.cos_nonneg_of_mem_Icc (by
    constructor <;> linarith [abs_le.1 hζM]))
  have hx : Real.exp ζ.re ≤ ρ' := (Real.le_log_iff_exp_le hρ').1 hre
  have hb := norm_eulerSum_sub_sum_le (hζM.trans_lt hM)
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

/-- The Euler series is not Gevrey of order `0`: it diverges for every `x ≠ 0`. -/
theorem not_isGevrey_zero_eulerCoeff : ¬ IsGevrey 0 eulerCoeff := fun h ↦ by
  obtain ⟨C, A, hCA⟩ := isGevrey_zero_iff.1 h
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop |A|).const_mul (|C| * |A|)
  rw [mul_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const one_pos).exists
  have h1 := (hCA (n + 1)).trans (le_abs_self _)
  rw [norm_eulerCoeff_succ, abs_mul, abs_pow, pow_succ'] at h1
  rw [mul_div_assoc', div_lt_one (by positivity)] at hn
  linarith

/-- The Euler series is `1`-summable in every direction `θ ∈ (-π, π)`, with sum `eulerSum`. -/
theorem isKSumOn_eulerSum {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    IsKSumOn 1 (θ - π / (2 * 1)) (θ + π / (2 * 1)) eulerCoeff eulerSum :=
  IsGevreyAsymp.isKSumOn (ρ := 1) (by simpa using isGevreyAsymp_eulerSum 1) (by ring_nf; rfl)
    (by linarith [hθ.1]) (by linarith [hθ.2]) one_pos

/-- The Euler series is not `1`-summable in the direction `π`: its sums on the two sides of the
negative real axis would agree, so `eulerSum` would be single-valued around `x = 0`, and the series
would converge. -/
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
  refine not_isGevrey_zero_eulerCoeff
    (hE.isGevrey_zero_of_add_two_pi_mul_I (by linarith) hρ fun ζ hζ hζ' ↦ ?_)
  obtain ⟨-, h3, -⟩ := mem_logSector.1 hζ
  obtain ⟨h4, h5, h6⟩ := mem_logSector.1 hζ'
  have him : (ζ + 2 * π * I).im = ζ.im + 2 * π := by simp
  rw [him] at h5 h6
  rw [← h₁ (mem_logSector.2 ⟨h4, by rw [him]; exact max_lt (by linarith) (by linarith),
      by rwa [him]⟩),
    h₂ (mem_logSector.2 ⟨h4, by rw [him]; linarith,
      by rw [him]; exact lt_min (by linarith) (by linarith)⟩)]
  simp

/-- **Summability of the Euler series** (Loday-Richaud, Example 1.1.4 and Comments 5.1.5 and 5.1.9):
it is `1`-summable in every direction of `(-π, π)` and not in the direction `π`. -/
theorem euler_isKSummable :
    (∀ θ ∈ Ioo (-π) π, IsKSummable 1 θ eulerCoeff) ∧ ¬ IsKSummable 1 π eulerCoeff :=
  ⟨fun _ hθ ↦ isKSummable_iff.2 (isKSumOn_eulerSum hθ).isKSummableOn, not_isKSummable_eulerCoeff_pi⟩

end TauCeti
