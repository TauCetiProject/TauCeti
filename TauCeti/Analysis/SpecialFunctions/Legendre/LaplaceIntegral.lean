/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Quadratic.Transformation
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.CosPow
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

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

With `r = (z² - 1)^{1/2} / z` the two right sides agree.

## Main results

* `Complex.integral_one_add_mul_cos_cpow`: `∫₀^π (1 + r cos φ)^ν dφ` as a value of `𝐅`.
* `Complex.associatedLegendreP_zero_eq_cpow_mul`: `P_ν(z) = z^ν 𝐅(-ν/2, (1 - ν)/2; 1; 1 - z⁻²)`
  for `Re z > 0`.
* `Complex.associatedLegendreP_zero_eq_integral`: **Laplace's first integral**, for `Re z > 0` and
  every `w` with `w² = z² - 1`.
* `Complex.associatedLegendreP_zero_eq_integral_neg_sub_one`: the same with the exponent `-ν - 1`.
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

/-! ### The integral of `(1 + r cos φ)^ν` -/

/-- The integral of the binomial series at the even index `2m` is the `m`-th coefficient of `𝐅`:
`C(ν, 2m) C(2m, m) / 4ᵐ = (-ν/2)ₘ ((1 - ν)/2)ₘ / m!²`. -/
private theorem choose_two_mul_mul_centralBinom (ν : ℂ) (m : ℕ) :
    Ring.choose ν (2 * m) * (m.centralBinom / 4 ^ m) =
      (regularizedGaussHGFunSeries (-ν / 2) ((1 - ν) / 2) 1).coeff m := by
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hc : (m.centralBinom : ℂ) * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast (mul_assoc _ _ _).symm.trans h
  have hp := TauCeti.ascPochhammer_eval_two_mul (-ν / 2) m
  rw [show 2 * (-ν / 2) = -ν by ring, show -ν / 2 + 1 / 2 = (1 - ν) / 2 by ring,
    ← TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow, (even_two_mul m).neg_one_pow, mul_one,
    ← hc] at hp
  rw [coeff_regularizedGaussHGFunSeries, add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  field_simp
  rw [← neg_div]
  linear_combination hp

/-- `∫₀^π (1 + r cos φ)^ν dφ` for `‖r‖ < 1`, by termwise integration of the binomial series. -/
private theorem integral_one_add_mul_cos_cpow_of_norm_lt_one (ν : ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    ∫ φ in (0 : ℝ)..π, (1 + r * Real.cos φ) ^ ν =
      π * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (r ^ 2) := by
  have hle (φ : ℝ) : ‖r * Real.cos φ‖ ≤ ‖r‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg r) (Real.abs_cos_le_one φ)
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π) (F := fun n φ => Ring.choose ν n * r ^ n * ((Real.cos φ ^ n : ℝ) : ℂ))
    (f := fun φ : ℝ => (1 + r * Real.cos φ) ^ ν) (fun n _ => ‖Ring.choose ν n * r ^ n‖)
    (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun n => .of_forall fun φ _ => by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)))
    (.of_forall fun _ _ => (hasSum_ringChoose_mul_pow ν hr).summable.norm) intervalIntegrable_const
    (.of_forall fun φ _ => (hasSum_ringChoose_mul_pow ν ((hle φ).trans_lt hr)).congr_fun fun n => by
      push_cast
      ring)
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hint
  -- the odd powers of the cosine integrate to zero
  have hodd : ∀ n ∉ range (2 * · : ℕ → ℕ),
      Ring.choose ν n * r ^ n * ((∫ φ in (0 : ℝ)..π, Real.cos φ ^ n : ℝ) : ℂ) = 0 :=
    fun n hn => by
      obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
      · exact absurd ⟨m, rfl⟩ hn
      · rw [TauCeti.integral_cos_pow_odd, ofReal_zero, mul_zero]
  have heven := ((mul_right_injective₀ two_ne_zero).hasSum_iff hodd).2 hint
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr two_ne_zero
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hr2]
  refine heven.unique (((hasSum_regularizedGaussHGFun _ _ _ hr2).mul_left (π : ℂ)).congr_fun
    fun m => ?_)
  rw [Function.comp_apply, TauCeti.integral_cos_pow_even,
    ← choose_two_mul_mul_centralBinom ν m, pow_mul]
  push_cast
  ring

/-- For `1 - r²` in the slit plane, `1 + r cos φ` lies in the slit plane. -/
private theorem one_add_mul_cos_mem_slitPlane {r : ℂ} (hr : 1 - r ^ 2 ∈ slitPlane) (φ : ℝ) :
    1 + r * Real.cos φ ∈ slitPlane := by
  obtain ⟨h₁, h₂⟩ := one_sub_sq_mem_slitPlane_iff.1 hr
  rcases le_total 0 (Real.cos φ) with h | h
  · simpa [sub_eq_add_neg] using one_sub_mul_ofReal_mem_slitPlane (z := -r)
      (by simpa using h₂) ⟨h, Real.cos_le_one φ⟩
  · simpa using one_sub_mul_ofReal_mem_slitPlane h₁ (t := -Real.cos φ)
      ⟨neg_nonneg.2 h, neg_le.1 (Real.neg_one_le_cos φ)⟩

/-- **The integral of a power of `1 + r cos φ`**: for `r` in the doubly cut plane
`ℂ \ ((-∞, -1] ∪ [1, ∞))`, that is `1 - r² ∈ slitPlane`, and every complex `ν`,
`∫₀^π (1 + r cos φ)^ν dφ = π 𝐅(-ν/2, (1 - ν)/2; 1; r²)`. -/
theorem integral_one_add_mul_cos_cpow (ν : ℂ) {r : ℂ} (hr : 1 - r ^ 2 ∈ slitPlane) :
    ∫ φ in (0 : ℝ)..π, (1 + r * Real.cos φ) ^ ν =
      π * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (r ^ 2) := by
  refine eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball (m := 2)
    (f := fun r : ℂ => ∫ φ in (0 : ℝ)..π, (1 + r * Real.cos φ) ^ ν)
    (g := fun r : ℂ => π * regularizedGaussHypergeometric (-ν / 2) ((1 - ν) / 2) 1 (r ^ 2))
    (DifferentiableOn.analyticOnNhd (fun s hs => ?_) (isOpen_setOf_one_sub_pow_mem_slitPlane 2))
    (fun s hs => ?_)
    (fun s hs => integral_one_add_mul_cos_cpow_of_norm_lt_one ν (mem_ball_zero_iff.1 hs)) hr
  · have h := TauCeti.hasDerivAt_intervalIntegral_smul_of_analyticAt (p := s) (x₀ := 0) (x₁ := π)
      (f := fun q : ℂ × ℂ => (1 + q.1 * cos q.2) ^ ν) (g := fun _ => 1) (fun φ _ => ?_)
      intervalIntegrable_const
    · simpa only [one_smul, ← ofReal_cos] using h.differentiableAt.differentiableWithinAt
    · refine AnalyticAt.cpow ?_ analyticAt_const ?_
      · exact analyticAt_const.add (analyticAt_fst.mul
          (analyticAt_cos.comp_of_eq analyticAt_snd rfl))
      · simpa only [← ofReal_cos] using one_add_mul_cos_mem_slitPlane hs φ
  · exact analyticAt_const.mul ((analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ hs).comp_of_eq
      (by fun_prop) rfl)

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
  rw [associatedLegendreP_def, zero_div, cpow_zero, one_mul, sub_zero,
    hF _ _ (mem_ball_zero_iff.1 h₁), TauCeti.ordinaryHypergeometric_symm (ν + 1), ← hz,
    show 4 * ((1 - z) / 2) * (1 - (1 - z) / 2) = 1 - z ^ 2 by ring,
    ← hF _ _ (mem_ball_zero_iff.1 h₂), regularizedGaussHypergeometric_pfaff _ _ _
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

/-- If `Re z > 0` and `w² = z² - 1`, then `|Re w| < Re z`. -/
private theorem abs_re_lt_re_of_sq_eq {z w : ℂ} (hz : 0 < z.re) (hw : w ^ 2 = z ^ 2 - 1) :
    |w.re| < z.re := by
  have h₁ := congrArg re hw
  have h₂ := congrArg im hw
  simp only [sq, mul_re, mul_im, sub_re, sub_im, one_re, one_im] at h₁ h₂
  refine abs_lt_of_sq_lt_sq ?_ hz.le
  by_contra! h
  have hprod : z.re ^ 2 * (z.im ^ 2 + 1) ≤ w.re ^ 2 * w.im ^ 2 :=
    mul_le_mul h (by linarith) (by positivity) (sq_nonneg _)
  have heq : w.re ^ 2 * w.im ^ 2 = z.re ^ 2 * z.im ^ 2 := by
    rw [← mul_pow, ← mul_pow, show w.re * w.im = z.re * z.im by linarith]
  linarith [pow_pos hz 2]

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
    have h₁ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hz))
    have h₂ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (hbase φ)))
    have hπ := slitPlane_arg_ne_pi (.inl hz)
    have h : (z + w * Real.cos φ).arg + z⁻¹.arg ∈ Ioc (-π) π := by
      rw [arg_inv, ite_eq_right hπ]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    rw [show 1 + w / z * Real.cos φ = (z + w * Real.cos φ) * z⁻¹ by field_simp, mul_cpow h,
      inv_cpow _ _ hπ, mul_left_comm, mul_inv_cancel₀ (cpow_ne_zero_iff.2 (.inl hz₀)), mul_one]
  have hslit : 1 - (w / z) ^ 2 ∈ slitPlane := by
    rw [hr, sub_sub_cancel]
    exact inv_mem_slitPlane_iff.2 (sq z ▸ TauCeti.mul_mem_slitPlane_of_re_pos hz hz)
  simp only [hsplit, intervalIntegral.integral_const_mul]
  rw [integral_one_add_mul_cos_cpow ν hslit, hr, associatedLegendreP_zero_eq_cpow_mul ν hz,
    mul_left_comm (z ^ ν), inv_mul_cancel_left₀ (ofReal_ne_zero.2 Real.pi_ne_zero)]

/-- Laplace's integral with the exponent `-ν - 1`, by the symmetry `P_{-ν-1} = P_ν`: for every
complex `ν`, `Re z > 0` and either square root `w` of `z² - 1`,
`P_ν(z) = π⁻¹ ∫₀^π (z + w cos φ)^{-ν-1} dφ`. -/
theorem associatedLegendreP_zero_eq_integral_neg_sub_one (ν : ℂ) {z w : ℂ} (hz : 0 < z.re)
    (hw : w ^ 2 = z ^ 2 - 1) :
    associatedLegendreP ν 0 z =
      (π : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..π, (z + w * Real.cos φ) ^ (-ν - 1) := by
  rw [← associatedLegendreP_neg_sub_one, associatedLegendreP_zero_eq_integral _ hz hw]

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
