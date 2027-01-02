/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.CosineIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Quadratic.Transformation
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Laplace's integral for the Legendre function of the first kind

For every complex degree `ν` and `Re z > 0`, Laplace's first integral (DLMF 14.12.7 at `μ = 0`) is

`P_ν(z) = π⁻¹ ∫₀^π (z + (z² - 1)^{1/2} cos φ)^ν dφ`,

with the principal power and either square root: replacing `φ` by `π - φ` changes the sign of the
root. The base has positive real part, so the integrand is continuous. Off `Re z > 0` the integral
is in general a different function.

The proof has two steps.

* The binomial series, integrated termwise, gives
  `∫₀^π (1 + r cos φ)^ν dφ = π 𝐅(-ν/2, (1 - ν)/2; 1; r²)` for `‖r‖ < 1`, where
  `𝐅 = Complex.regularizedGaussHypergeometric`. By the identity theorem it holds on
  `ℂ \ ((-∞, -1] ∪ [1, ∞))`.
* The quadratic transformation DLMF 15.8.18 and Pfaff's transformation give
  `P_ν(z) = z^ν 𝐅(-ν/2, (1 - ν)/2; 1; 1 - z⁻²)` near `z = 1`, and the identity theorem extends
  this to `Re z > 0`.

With `r = (z² - 1)^{1/2} / z` the hypergeometric factors agree. Multiplying the
first identity by `z^ν / π` and combining the principal powers gives Laplace's integral.

## Main results

* `Complex.associatedLegendreP_zero_eq_cpow_mul`: `P_ν(z) = z^ν 𝐅(-ν/2, (1 - ν)/2; 1; 1 - z⁻²)`
  for `Re z > 0`.
* `Complex.associatedLegendreP_zero_eq_integral`: **Laplace's first integral**, for `Re z > 0` and
  every `w` with `w² = z² - 1`.
* `Complex.associatedLegendreP_zero_eq_integral_cpow`: Laplace's first integral with the square
  root `(z - 1)^{1/2} (z + 1)^{1/2}`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §15·23, p. 312.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (7.4.2), p. 172.
* N. M. Temme, *Special Functions*, Wiley, 1996, (8.45), p. 204.
* NIST *Digital Library of Mathematical Functions*, 14.12.7, 15.8.1 and 15.8.18,
  <https://dlmf.nist.gov/14.12>.

The method follows B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Legendre/Laplace.lean`, where the integral formula is proved for real `z ≥ 1`.
-/

public section

open Filter Set MeasureTheory
open scoped Real Topology

namespace Complex

/-! ### The hypergeometric form in the variable `1 - z⁻²` -/

/-- `P_ν(z) = z^ν 𝐅(-ν/2, (1 - ν)/2; 1; 1 - z⁻²)` near `z = 1`, from the quadratic transformation
DLMF 15.8.18 and Pfaff's transformation. -/
private theorem associatedLegendreP_zero_eventuallyEq (ν : ℂ) :
    associatedLegendreP ν 0 =ᶠ[𝓝 1] fun z =>
      z ^ ν * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (1 - (z ^ 2)⁻¹) := by
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -k := ne_neg_natCast_of_re_pos (by norm_num)
  have hF (a b : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
      regularizedGaussHypergeometric a b 1 x = ₂F₁ a b 1 x := by
    rw [← gaussHypergeometric_eq_ordinaryHypergeometric a b hc hx, gaussHypergeometric_def,
      Gamma_one, one_mul]
  have hq := TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq (a := -ν / 2)
    (b := (ν + 1) / 2) (by
      rw [show -ν / 2 + (ν + 1) / 2 + 1 / 2 = 1 by ring]
      exact fun k h => hc k (by rw [h, neg_neg]))
  rw [show -ν / 2 + (ν + 1) / 2 + 1 / 2 = 1 by ring, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero] at hq
  have ht : Tendsto (fun z : ℂ => (1 - z) / 2) (𝓝 1) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have ht' : Tendsto (fun z : ℂ => 1 - z ^ 2) (𝓝 1) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds 0 one_pos
  filter_upwards [ht.eventually hq, ht hball, ht' hball,
    (isOpen_lt continuous_const continuous_re).mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)]
    with z hz h₁ h₂ hre
  have hz₀ : z ≠ 0 := ne_zero_of_re_pos hre
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hre))
  have hpow : (z ^ 2) ^ (ν / 2) = z ^ ν := by
    rw [← cpow_ofNat_mul' (by linarith [harg.1]) (by linarith [harg.2]),
      mul_div_cancel₀ _ two_ne_zero]
  have hsub : (1 - z ^ 2) / (1 - z ^ 2 - 1) = 1 - (z ^ 2)⁻¹ := by
    rw [show 1 - z ^ 2 - 1 = -z ^ 2 by ring]
    field_simp
    ring
  calc
    associatedLegendreP ν 0 z =
        regularizedGaussHypergeometric (ν + 1) (-ν) 1 ((1 - z) / 2) := by
      simp [associatedLegendreP_def]
    _ = ₂F₁ (-ν) (ν + 1) 1 ((1 - z) / 2) := by
      rw [hF _ _ (mem_ball_zero_iff.1 h₁), TauCeti.ordinaryHypergeometric_symm]
    _ = ₂F₁ (-ν / 2) ((ν + 1) / 2) 1 (1 - z ^ 2) := by
      rw [← hz, show 4 * ((1 - z) / 2) * (1 - (1 - z) / 2) = 1 - z ^ 2 by ring]
    _ = regularizedGaussHypergeometric (-ν / 2) ((ν + 1) / 2) 1 (1 - z ^ 2) :=
      (hF _ _ (mem_ball_zero_iff.1 h₂)).symm
    _ = _ := by
      rw [regularizedGaussHypergeometric_pfaff _ _ _
        (by simpa [sq] using TauCeti.mul_mem_slitPlane_of_re_pos hre hre), hsub, sub_sub_cancel,
        show -(-ν / 2) = ν / 2 by ring, hpow, show 1 - (ν + 1) / 2 = (1 - ν) / 2 by ring]

/-- **The Legendre function in the variable `1 - z⁻²`**: for `Re z > 0` and every complex `ν`,
`P_ν(z) = z^ν 𝐅(-ν/2, (1 - ν)/2; 1; 1 - z⁻²)`, from the quadratic transformation DLMF 15.8.18 and
Pfaff's transformation DLMF 15.8.1. -/
theorem associatedLegendreP_zero_eq_cpow_mul (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    associatedLegendreP ν 0 z =
      z ^ ν * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (1 - (z ^ 2)⁻¹) := by
  have hf : AnalyticOnNhd ℂ (associatedLegendreP ν 0) {z | 0 < z.re} := fun w hw => by
    have h : AnalyticAt ℂ
        (fun z => regularizedGaussHypergeometric (ν + 1) (-ν) 1 ((1 - z) / 2)) w :=
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _
        (one_sub_one_sub_div_two_mem_slitPlane_iff.2
          (.inl (by simpa using add_pos one_pos hw)))).comp_of_eq (by fun_prop) rfl
    simpa [funext (associatedLegendreP_def ν 0)] using h
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => z ^ ν *
      regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (1 - (z ^ 2)⁻¹)) {z | 0 < z.re} :=
    fun w hw => by
      have hw₀ : w ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_re_pos hw)
      exact (analyticAt_id.cpow analyticAt_const (.inl hw)).mul
        ((analyticOnNhd_regularizedGaussHypergeometric _ _ _ _
          (by simpa [← sq] using TauCeti.mul_mem_slitPlane_of_re_pos hw hw)).comp_of_eq
            (analyticAt_const.sub (AnalyticAt.inv (by fun_prop) hw₀)) rfl)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) (associatedLegendreP_zero_eventuallyEq ν) hz

/-! ### Laplace's integral -/

/-- **Laplace's first integral** (DLMF 14.12.7 at `μ = 0`): for every complex `ν`, `Re z > 0` and
either square root `w` of `z² - 1`, `P_ν(z) = π⁻¹ ∫₀^π (z + w cos φ)^ν dφ`, with the principal
power. The base `z + w cos φ` has positive real part. -/
theorem associatedLegendreP_zero_eq_integral (ν : ℂ) {z w : ℂ} (hz : 0 < z.re)
    (hw : w ^ 2 = z ^ 2 - 1) :
    associatedLegendreP ν 0 z = (π : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..π, (z + w * Real.cos φ) ^ ν := by
  have hz₀ : z ≠ 0 := ne_zero_of_re_pos hz
  have hr : (w / z) ^ 2 = 1 - (z ^ 2)⁻¹ := by
    rw [div_pow, hw]
    field_simp
  have hbase (φ : ℝ) : 0 < (z + w * Real.cos φ).re := by
    have h : |w.re * Real.cos φ| ≤ |w.re| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)
    rw [add_re, re_mul_ofReal]
    linarith [neg_abs_le (w.re * Real.cos φ), abs_re_lt_re_of_sq_eq hz hw]
  have hsplit (φ : ℝ) : (z + w * Real.cos φ) ^ ν = z ^ ν * (1 + w / z * Real.cos φ) ^ ν := by
    rw [show 1 + w / z * Real.cos φ = (z + w * Real.cos φ) / z by field_simp,
      TauCeti.div_cpow_of_re_nonneg_of_re_pos (hbase φ).le hz ν,
      mul_div_cancel₀ _ (cpow_ne_zero_iff.2 (.inl hz₀))]
  have hslit : 1 - (w / z) ^ 2 ∈ slitPlane := by
    rw [hr, sub_sub_cancel]
    exact inv_mem_slitPlane_iff.2 (sq z ▸ TauCeti.mul_mem_slitPlane_of_re_pos hz hz)
  simp only [hsplit, intervalIntegral.integral_const_mul]
  rw [integral_one_add_mul_cos_cpow ν hslit, hr, associatedLegendreP_zero_eq_cpow_mul ν hz,
    mul_left_comm (z ^ ν), inv_mul_cancel_left₀ (ofReal_ne_zero.2 Real.pi_ne_zero)]

/-- **Laplace's first integral** (DLMF 14.12.7 at `μ = 0`) with the square root
`(z - 1)^{1/2} (z + 1)^{1/2}` of `z² - 1`, which is holomorphic on `ℂ \ (-∞, 1]`: for every
complex `ν` and `Re z > 0`,
`P_ν(z) = π⁻¹ ∫₀^π (z + (z - 1)^{1/2} (z + 1)^{1/2} cos φ)^ν dφ`. -/
theorem associatedLegendreP_zero_eq_integral_cpow (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    associatedLegendreP ν 0 z = (π : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..π,
      (z + (z - 1) ^ (1 / 2 : ℂ) * (z + 1) ^ (1 / 2 : ℂ) * Real.cos φ) ^ ν :=
  associatedLegendreP_zero_eq_integral ν hz (by
    simp only [mul_pow, one_div, cpow_ofNat_inv_pow]
    ring)

end Complex
