/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Horizontal

/-!
# An integral representation of a product of two reciprocal Gamma functions

For complex parameters `u` and `v` with `Re (u + v) > 2`, the product
`1 / (Γ(u) Γ(v))` is the integral over `(-π, π)` of a power of `2 cos (x / 2)` against an
exponential. Equivalently, this gives the inverse Fourier transform of that compactly supported
function. This is the representation underlying Ramanujan's integral of four reciprocal Gamma
functions.

## Main results

* `Complex.inv_Gamma_mul_inv_Gamma_eq_integral_cos_cpow`: the integral representation.
* `Complex.fourier_reciprocalGammaKernel`: the Fourier transform of the kernel.
* `Complex.integral_inv_Gamma_add_mul_inv_Gamma_sub_mul_cexp`: Fourier inversion for the kernel.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin-Barnes Integrals*, Cambridge University Press,
  2001, section 3.3.5, equations (3.3.41)–(3.3.42).
* NIST Digital Library of Mathematical Functions, equation 5.12.6,
  <https://dlmf.nist.gov/5.12.E6>.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology FourierTransform

namespace Complex

/-- The extension by zero to the real line of
`(2 cos (x / 2)) ^ (u + v - 2) * exp (i x (u - v) / 2) / Γ(u + v - 1)` on `(-π, π)`. -/
def reciprocalGammaKernel (u v : ℂ) (x : ℝ) : ℂ :=
  if x ∈ Ioo (-π) π then
    ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ (u + v - 2) *
      cexp (I * x * ((u - v) / 2)) / Gamma (u + v - 1)
  else 0

private lemma summable_binomial_norm (α : ℂ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖Ring.choose α n * (r : ℂ) ^ n‖) :=
  (hasSum_ringChoose_mul_pow α (z := (r : ℂ)) (by simpa [abs_of_nonneg hr] using hr1)).summable.norm

private lemma integral_exp_I_mul (μ : ℂ) (hμ : μ ≠ 0) :
    (2 * (π : ℂ))⁻¹ * (∫ x in Ioo (-π) π, cexp (I * μ * x)) =
      sin (π * μ) / (π * μ) := by
  have hI : I * μ ≠ 0 := mul_ne_zero I_ne_zero hμ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith
      [Real.pi_pos]),
    integral_exp_mul_complex hI]
  have hsin : sin (π * μ) =
      (cexp (-(π * μ) * I) - cexp (π * μ * I)) * I / 2 := rfl
  rw [hsin]
  have e1 : cexp (I * μ * π) = cexp (π * μ * I) := by ring_nf
  have e2 : cexp (I * μ * (-π : ℝ)) = cexp (-(π * μ) * I) := by push_cast; ring_nf
  rw [e1, e2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp [I_sq]
  ring

private lemma sin_pi_mul_add_nat (μ : ℂ) (n : ℕ) :
    sin (π * (μ + n)) = (-1 : ℂ) ^ n * sin (π * μ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (π : ℂ) * (μ + (n + 1 : ℕ)) = π * (μ + n) + π := by push_cast; ring
    rw [this, sin_add_pi, ih, pow_succ]
    ring

private lemma integral_Ioo_cpow (μ : ℂ) (hμ : 0 < μ.re) :
    (∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (μ - 1)) = 1 / μ := by
  rw [← betaIntegral_eval_one_right hμ, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp


private lemma norm_cpow_le_of_norm_le_two {z α : ℂ} (hz : z ≠ 0) (hz2 : ‖z‖ ≤ 2)
    (hα : 0 ≤ α.re) : ‖z ^ α‖ ≤ (2 : ℝ) ^ α.re * Real.exp (π * |α.im|) := by
  rw [norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul
  · exact Real.rpow_le_rpow (norm_nonneg z) hz2 hα
  · apply Real.exp_le_exp.mpr
    have h1 : -(arg z * α.im) ≤ |arg z * α.im| := neg_le_abs _
    have h2 : |arg z * α.im| = |arg z| * |α.im| := abs_mul _ _
    have h3 : |arg z| ≤ π := abs_arg_le_pi z
    nlinarith [abs_nonneg α.im]
  · positivity
  · positivity

private lemma one_add_mul_exp_mem_slitPlane {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    1 + (r : ℂ) * cexp (I * x) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  have hre : (1 + (r : ℂ) * cexp (I * x)).re = 1 + r * Real.cos x := by
    rw [mul_comm I, exp_ofReal_mul_I]
    simp only [add_re, add_im, one_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have him : (1 + (r : ℂ) * cexp (I * x)).im = r * Real.sin x := by
    rw [mul_comm I, exp_ofReal_mul_I]
    simp only [add_re, add_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [hre] at h
  rw [him] at h
  have hsin : Real.sin x = 0 := by
    rcases mul_eq_zero.mp h.2 with h0 | h0
    · subst h0; linarith [h.1]
    · exact h0
  have hc : Real.cos x ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
  have : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  rcases sq_eq_one_iff.mp hc with h1 | h1
  · rw [h1] at h; nlinarith [h.1]
  · rw [h1] at h; nlinarith [h.1]

private lemma cos_half_pos {x : ℝ} (hx : x ∈ Ioo (-π) π) : 0 < Real.cos (x / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hx.1, hx.2]

private lemma one_add_exp_eq (x : ℝ) :
    1 + cexp (I * x) = ((2 * Real.cos (x / 2) : ℝ) : ℂ) * cexp (I * ((x / 2 : ℝ) : ℂ)) := by
  have h1 : cexp (I * ((x / 2 : ℝ) : ℂ)) * cexp (-(I * ((x / 2 : ℝ) : ℂ))) = 1 := by
    rw [← exp_add]; simp
  have h2 : cexp (I * ((x / 2 : ℝ) : ℂ)) * cexp (I * ((x / 2 : ℝ) : ℂ)) = cexp (I * x) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hc : ((2 * Real.cos (x / 2) : ℝ) : ℂ) =
      cexp (I * ((x / 2 : ℝ) : ℂ)) + cexp (-(I * ((x / 2 : ℝ) : ℂ))) := by
    push_cast
    rw [cos]
    simp only [mul_comm]
    ring_nf
  rw [hc, add_mul]
  linear_combination -h1 - h2

private lemma one_add_exp_cpow {x : ℝ} (hx : x ∈ Ioo (-π) π) (α : ℂ) :
    (1 + cexp (I * x)) ^ α =
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α * cexp (I * ((x / 2 : ℝ) : ℂ) * α) := by
  have hp : 0 < 2 * Real.cos (x / 2) := by linarith [cos_half_pos hx]
  have hp' : ((2 * Real.cos (x / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hlog : log (cexp (I * ((x / 2 : ℝ) : ℂ))) = I * ((x / 2 : ℝ) : ℂ) := by
    apply log_exp <;> simp <;> linarith [hx.1, hx.2, Real.pi_pos]
  rw [one_add_exp_eq, cpow_def_of_ne_zero (mul_ne_zero hp' (exp_ne_zero _)),
    cpow_def_of_ne_zero hp', log_ofReal_mul hp (exp_ne_zero _), hlog, ← exp_add,
    ofReal_log hp.le]
  congr 1
  ring

private lemma norm_cexp_I_mul_le {μ : ℂ} {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    ‖cexp (I * μ * x)‖ ≤ Real.exp (π * |μ.im|) := by
  rw [norm_exp]
  apply Real.exp_le_exp.mpr
  have : (I * μ * x).re = -(μ.im * x) := by simp [mul_re, mul_im]
  rw [this]
  have hx' : |x| ≤ π := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  calc -(μ.im * x) ≤ |μ.im * x| := neg_le_abs _
    _ = |μ.im| * |x| := abs_mul _ _
    _ ≤ |μ.im| * π := by gcongr
    _ = π * |μ.im| := mul_comm _ _

private lemma norm_one_add_le_two {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖1 + w‖ ≤ 2 := by
  calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 2 := by simp; linarith

private lemma integrableOn_Ioo_cpow_sub_one (lam : ℂ) (hlam : 0 < lam.re) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (lam - 1)) (Ioo 0 1) := by
  have h := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1)
    (r := lam - 1) (by simp; linarith)
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h

private lemma hasSum_integral_circle (α lam : ℂ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun n : ℕ ↦ ∫ x in Ioo (-π) π,
        (Ring.choose α n * (r : ℂ) ^ n) * cexp (I * (lam + n) * x))
      (∫ x in Ioo (-π) π, (1 + (r : ℂ) * cexp (I * x)) ^ α * cexp (I * lam * x)) := by
  have hc : Summable (fun n ↦ ‖Ring.choose α n * (r : ℂ) ^ n‖) :=
    summable_binomial_norm α hr hr1
  have hnorm : ∀ x : ℝ, ‖(r : ℂ) * cexp (I * x)‖ = r := by
    intro x; simp [norm_exp, abs_of_nonneg hr]
  refine hasSum_integral_of_dominated_convergence
    (fun n _ ↦ ‖Ring.choose α n * (r : ℂ) ^ n‖ * Real.exp (π * |lam.im|))
    (fun n ↦ by fun_prop) ?_ ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]
    gcongr
    simpa using norm_cexp_I_mul_le (μ := lam + n) hx
  · exact Eventually.of_forall fun _ ↦ hc.mul_right _
  · exact integrableOn_const (by simp)
  · refine Eventually.of_forall fun x ↦ ?_
    have h := (hasSum_ringChoose_mul_pow α (z := (r : ℂ) * cexp (I * x))
      (by rw [hnorm]; exact hr1)).mul_right (cexp (I * lam * x))
    refine h.congr_fun ?_
    intro n
    simp only [mul_pow]
    rw [show I * (lam + n) * (x : ℂ) = n * (I * x) + I * lam * x by ring, exp_add,
      exp_natCast_mul]
    ring

private lemma hasSum_integral_unitInterval (α lam : ℂ) (hlam : 0 < lam.re) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1,
        ((Ring.choose α n * (r : ℂ) ^ n) * (-1 : ℂ) ^ n) * (s : ℂ) ^ (lam + n - 1))
      (∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (lam - 1) * (1 - (r : ℂ) * s) ^ α) := by
  have hc : Summable (fun n ↦ ‖Ring.choose α n * (r : ℂ) ^ n‖) :=
    summable_binomial_norm α hr hr1
  have hint : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (lam - 1)) (Ioo 0 1) :=
    integrableOn_Ioo_cpow_sub_one lam hlam
  have hpow : ∀ s : ℝ, 0 < s → ∀ n : ℕ,
      (s : ℂ) ^ (lam + n - 1) = (s : ℂ) ^ (lam - 1) * (s : ℂ) ^ n := by
    intro s hs n
    rw [show lam + n - 1 = (lam - 1) + (n : ℂ) by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hs.ne'), cpow_natCast]
  refine hasSum_integral_of_dominated_convergence
    (fun n s ↦ ‖(Ring.choose α n * (r : ℂ) ^ n)‖ * ‖(s : ℂ) ^ (lam - 1)‖)
    (fun n ↦ by
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.pow_const
          _)).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hpow s hs.1 n]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have hs1 : ‖(s : ℂ) ^ n‖ ≤ 1 := by
      rw [norm_pow, norm_real, Real.norm_of_nonneg hs.1.le]
      exact pow_le_one₀ hs.1.le hs.2.le
    simp only [norm_pow] at hs1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left hs1 (norm_nonneg _)).trans_eq (mul_one _)
  · exact Eventually.of_forall fun s ↦ hc.mul_right _
  · simp_rw [tsum_mul_right]
    exact hint.norm.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hz : ‖-( (r : ℂ) * s)‖ < 1 := by
      simp only [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg hs.1.le]
      nlinarith [hs.1, hs.2]
    have h := (hasSum_ringChoose_mul_pow α (z := -((r : ℂ) * s)) hz).mul_left ((s : ℂ) ^ (lam - 1))
    rw [← sub_eq_add_neg] at h
    refine h.congr_fun ?_
    intro n
    rw [hpow s hs.1 n]
    simp only [neg_eq_neg_one_mul ((r : ℂ) * s), mul_pow]
    ring

/-- Inside the disc, the integral is expressed through an integral over the unit interval. -/
private lemma integral_disc (α lam : ℂ) (hlam : 0 < lam.re) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) :
    (2 * (π : ℂ))⁻¹ *
        (∫ x in Ioo (-π) π, (1 + (r : ℂ) * cexp (I * x)) ^ α * cexp (I * lam * x)) =
      sin (π * lam) / π *
        ∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (lam - 1) * (1 - (r : ℂ) * s) ^ α := by
  let c : ℕ → ℂ := fun n ↦ Ring.choose α n * (r : ℂ) ^ n
  have hln : ∀ n : ℕ, 0 < (lam + n).re := by
    intro n; simp only [add_re, natCast_re]; positivity
  have hne : ∀ n : ℕ, lam + n ≠ 0 := by
    intro n h; have := hln n; rw [h] at this; simp at this
  -- Expansion on the circle.
  have hA := hasSum_integral_circle α lam hr hr1
  -- Expansion on the unit interval.
  have hB := hasSum_integral_unitInterval α lam hlam hr hr1
  have hterm : ∀ n : ℕ,
      (2 * (π : ℂ))⁻¹ * (∫ x in Ioo (-π) π, c n * cexp (I * (lam + n) * x)) =
      sin (π * lam) / π *
        ∫ s in Ioo (0 : ℝ) 1, (c n * (-1 : ℂ) ^ n) * (s : ℂ) ^ (lam + n - 1) := by
    intro n
    rw [integral_const_mul, integral_const_mul, integral_Ioo_cpow _ (hln n),
      mul_left_comm, integral_exp_I_mul _ (hne n), sin_pi_mul_add_nat]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne n]
  exact (hA.mul_left _).unique (((hB.mul_left _).congr_fun fun n ↦ hterm n))

private lemma tendsto_approx :
    Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private def approxSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)

private lemma approx_bounds (k : ℕ) :
    0 ≤ (1 - 1 / ((k : ℝ) + 1) : ℝ) ∧ (1 - 1 / ((k : ℝ) + 1) : ℝ) < 1 := by
  have h : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have h' : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  constructor <;> linarith

private lemma tendsto_integral_circle_boundary (α lam : ℂ) (hα : 0 < α.re) :
    Tendsto
      (fun k ↦ ∫ x in Ioo (-π) π,
        (1 + (approxSeq k : ℂ) * cexp (I * x)) ^ α * cexp (I * lam * x)) atTop
      (𝓝 (∫ x in Ioo (-π) π, (1 + cexp (I * x)) ^ α * cexp (I * lam * x))) := by
  have hr : ∀ k, 0 ≤ approxSeq k ∧ approxSeq k < 1 := approx_bounds
  let C := (2 : ℝ) ^ α.re * Real.exp (π * |α.im|)
  have hlim : Tendsto approxSeq atTop (𝓝 1) := tendsto_approx
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ C * Real.exp (π * |lam.im|)) (fun k ↦ by fun_prop)
    (integrableOn_const (by simp)) ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := one_add_mul_exp_mem_slitPlane (hr k).1 (hr k).2 x
    rw [norm_mul]
    refine mul_le_mul ?_ (norm_cexp_I_mul_le hx) (norm_nonneg _) (by positivity)
    apply norm_cpow_le_of_norm_le_two (slitPlane_ne_zero hs) _ hα.le
    apply norm_one_add_le_two
    simp [norm_exp, abs_of_nonneg (hr k).1, (hr k).2.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hslit : 1 + cexp (I * x) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      left
      -- The real part is 1 + cos x, which is positive in the open interval.
      have : (1 + cexp (I * x)).re = 1 + Real.cos x := by
        rw [mul_comm I, exp_ofReal_mul_I]
        simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
        ring
      rw [this]
      have hcos : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by
        have := Real.cos_two_mul (x / 2)
        rw [show 2 * (x / 2) = x by ring] at this
        linarith
      rw [hcos]
      have := cos_half_pos hx
      positivity
    have ht : Tendsto (fun k ↦ 1 + (approxSeq k : ℂ) * cexp (I * x)) atTop
        (𝓝 (1 + cexp (I * x))) := by
      have := ((continuous_ofReal.tendsto 1).comp hlim).mul_const (cexp (I * x))
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add this
    exact (((ContinuousAt.cpow (f := fun z : ℂ ↦ z) (g := fun _ ↦ α) continuousAt_id
        continuousAt_const hslit).tendsto.comp ht)).mul_const _

private lemma tendsto_integral_unitInterval_boundary (α lam : ℂ) (hα : 0 < α.re)
    (hlam : 0 < lam.re) :
    Tendsto
      (fun k ↦ ∫ s in Ioo (0 : ℝ) 1,
        (s : ℂ) ^ (lam - 1) * (1 - (approxSeq k : ℂ) * s) ^ α) atTop
      (𝓝 (∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (lam - 1) * (1 - (s : ℂ)) ^ α)) := by
  have hr : ∀ k, 0 ≤ approxSeq k ∧ approxSeq k < 1 := approx_bounds
  let C := (2 : ℝ) ^ α.re * Real.exp (π * |α.im|)
  have hlim : Tendsto approxSeq atTop (𝓝 1) := tendsto_approx
  have hint := integrableOn_Ioo_cpow_sub_one lam hlam
  refine tendsto_integral_of_dominated_convergence
    (fun s ↦ ‖(s : ℂ) ^ (lam - 1)‖ * C) (fun k ↦ by fun_prop)
    (hint.norm.mul_const _) ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    gcongr
    have hpos : 0 < 1 - approxSeq k * s := by
      have := (hr k).1; have := (hr k).2; nlinarith [hs.1, hs.2]
    have heq : (1 - (approxSeq k : ℂ) * s) = ((1 - approxSeq k * s : ℝ) : ℂ) := by
        push_cast; ring
    apply norm_cpow_le_of_norm_le_two _ _ hα.le
    · rw [heq]; exact ofReal_ne_zero.mpr hpos.ne'
    · rw [heq, norm_real, Real.norm_of_nonneg hpos.le]
      nlinarith [(hr k).1, hs.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hslit : 1 - (s : ℂ) ∈ slitPlane := by
      rw [show 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith [hs.2])
    have ht : Tendsto (fun k ↦ 1 - (approxSeq k : ℂ) * s) atTop (𝓝 (1 - (s : ℂ))) := by
      have := ((continuous_ofReal.tendsto 1).comp hlim).mul_const (s : ℂ)
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub this
    exact (((ContinuousAt.cpow (f := fun z : ℂ ↦ z) (g := fun _ ↦ α) continuousAt_id
        continuousAt_const hslit).tendsto.comp ht)).const_mul _

/-- The representation under the additional restriction `Re lam > 0`. -/
private lemma integral_boundary (α lam : ℂ) (hα : 0 < α.re) (hlam : 0 < lam.re) :
    (2 * (π : ℂ))⁻¹ *
        (∫ x in Ioo (-π) π, (1 + cexp (I * x)) ^ α * cexp (I * lam * x)) =
      Gamma (α + 1) * (Gamma (1 - lam))⁻¹ * (Gamma (lam + α + 1))⁻¹ := by
  have hr : ∀ k, 0 ≤ approxSeq k ∧ approxSeq k < 1 := approx_bounds
  have hL := tendsto_integral_circle_boundary α lam hα
  have hR := tendsto_integral_unitInterval_boundary α lam hα hlam
  have hleft := hL.const_mul (2 * (π : ℂ))⁻¹
  have hright := hR.const_mul (sin (π * lam) / π)
  have heq := tendsto_nhds_unique hleft
    (hright.congr fun k ↦ (integral_disc α lam hlam (hr k).1 (hr k).2).symm)
  rw [heq]
  have hα1 : 0 < (α + 1).re := by simp; linarith
  have hbeta : (∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (lam - 1) * (1 - (s : ℂ)) ^ α) =
      betaIntegral lam (α + 1) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp
  have hb := Gamma_mul_Gamma_eq_betaIntegral hlam hα1
  have hrefl : sin (π * lam) / π * Gamma lam = (Gamma (1 - lam))⁻¹ := by
    have h := inv_Gamma_mul_inv_Gamma_one_sub lam
    have hg : Gamma lam ≠ 0 := Gamma_ne_zero_of_re_pos hlam
    rw [← h]
    field_simp
  rw [hbeta]
  have hs1 : Gamma (lam + (α + 1)) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hB : betaIntegral lam (α + 1) =
      Gamma lam * Gamma (α + 1) * (Gamma (lam + (α + 1)))⁻¹ := by
    rw [hb]; field_simp
  rw [hB, ← add_assoc]
  linear_combination (Gamma (α + 1) * (Gamma (lam + α + 1))⁻¹) * hrefl

/-- The value of the reciprocal Gamma kernel on its supporting interval. -/
@[simp]
theorem reciprocalGammaKernel_of_mem (u v : ℂ) {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    reciprocalGammaKernel u v x =
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ (u + v - 2) *
        cexp (I * x * ((u - v) / 2)) / Gamma (u + v - 1) := by
  simp [reciprocalGammaKernel, hx]

/-- The reciprocal Gamma kernel vanishes outside `(-π, π)`. -/
@[simp]
theorem reciprocalGammaKernel_of_notMem (u v : ℂ) {x : ℝ} (hx : x ∉ Ioo (-π) π) :
    reciprocalGammaKernel u v x = 0 := by
  simp [reciprocalGammaKernel, hx]

private lemma integral_reciprocalGammaKernel (u v : ℂ) :
    (∫ x : ℝ, reciprocalGammaKernel u v x) = ∫ x in Ioo (-π) π, reciprocalGammaKernel u
        v x := by
  rw [← integral_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (-π) π <;> simp [hx]

private lemma analyticOnNhd_integral_cos_cpow (α : ℂ) (hα : 0 < α.re) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ x in Ioo (-π) π,
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α * cexp (I * x * w) / Gamma (α + 1)) univ := by
  refine TauCeti.analyticOnNhd_integral_of_dominated isOpen_univ
    (fun w _ ↦ by fun_prop) ?_ ?_
  · intro w _
    refine ⟨Metric.ball w 1, Metric.ball_mem_nhds w one_pos,
      fun _ ↦ (2 : ℝ) ^ α.re * Real.exp (π * (‖w‖ + 1)) / ‖Gamma (α + 1)‖,
      integrableOn_const (by simp), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx y hy
    rw [norm_div, norm_mul]
    gcongr
    · rw [norm_cpow_eq_rpow_re_of_pos (by linarith [cos_half_pos hx])]
      gcongr
      · linarith [cos_half_pos hx]
      · linarith [Real.cos_le_one (x / 2)]
    · have he : cexp (I * ↑x * y) = cexp (I * y * ↑x) := by ring_nf
      rw [he]
      refine (norm_cexp_I_mul_le hx).trans ?_
      gcongr
      have hd : ‖y - w‖ < 1 := by simpa [dist_eq_norm] using hy
      calc |y.im| ≤ ‖y‖ := abs_im_le_norm y
        _ = ‖(y - w) + w‖ := by ring_nf
        _ ≤ ‖y - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + 1 := by linarith
  · refine Eventually.of_forall fun x ↦ ?_
    fun_prop

private lemma integral_cos_cpow_eq_integral_one_add_exp (α w : ℂ) :
    (∫ x in Ioo (-π) π, ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α *
      cexp (I * x * w) / Gamma (α + 1)) =
    (∫ x in Ioo (-π) π, (1 + cexp (I * x)) ^ α *
      cexp (I * (1 - ((α + 2) / 2 - w)) * x)) / Gamma (α + 1) := by
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [one_add_exp_cpow hx]
  rw [show ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α *
      cexp (I * ((x / 2 : ℝ) : ℂ) * α) *
      cexp (I * (1 - ((α + 2) / 2 - w)) * x) =
    ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α *
      (cexp (I * ((x / 2 : ℝ) : ℂ) * α) *
      cexp (I * (1 - ((α + 2) / 2 - w)) * x)) by ring]
  rw [← exp_add]
  congr 3
  push_cast
  ring

private lemma representation_aux (α w : ℂ) (hα : 0 < α.re) :
    (Gamma ((α + 2) / 2 + w))⁻¹ * (Gamma ((α + 2) / 2 - w))⁻¹ =
      (2 * (π : ℂ))⁻¹ *
        ∫ x in Ioo (-π) π, ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α *
          cexp (I * x * w) / Gamma (α + 1) := by
  let f : ℂ → ℂ := fun w ↦ (Gamma ((α + 2) / 2 + w))⁻¹ * (Gamma ((α + 2) / 2 - w))⁻¹
  let g : ℂ → ℂ := fun w ↦ (2 * (π : ℂ))⁻¹ *
        ∫ x in Ioo (-π) π, ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α *
          cexp (I * x * w) / Gamma (α + 1)
  have hf : AnalyticOnNhd ℂ f univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    exact (Differentiable.mul
        (differentiable_one_div_Gamma.comp (by fun_prop))
        (differentiable_one_div_Gamma.comp (by fun_prop))).differentiableOn
  have hg0 := analyticOnNhd_integral_cos_cpow α hα
  have hg : AnalyticOnNhd ℂ g univ := fun w hw ↦ analyticAt_const.mul (hg0 w hw)
  -- The direct computation applies on the half-plane where `Re v < 1`.
  let W : ℝ := ((α + 2) / 2).re
  have hlocal : ∀ w : ℂ, W - 1 < w.re → f w = g w := by
    intro w hw
    have hlam : 0 < (1 - ((α + 2) / 2 - w)).re := by
      simp only [sub_re, one_re]
      dsimp [W] at hw
      linarith
    have h := integral_boundary α (1 - ((α + 2) / 2 - w)) hα hlam
    have e1 : 1 - (1 - ((α + 2) / 2 - w)) = (α + 2) / 2 - w := by ring
    have e2 : (1 - ((α + 2) / 2 - w)) + α + 1 = (α + 2) / 2 + w := by ring
    rw [e1, e2] at h
    have hint := integral_cos_cpow_eq_integral_one_add_exp α w
    have hG : Gamma (α + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    dsimp only [f, g]
    rw [hint, ← mul_div_assoc, h]
    field_simp
  let w₀ : ℂ := ((W : ℝ) : ℂ)
  have hev : f =ᶠ[𝓝 w₀] g := by
    have hop : IsOpen {w : ℂ | W - 1 < w.re} := isOpen_lt continuous_const continuous_re
    have hmem : w₀ ∈ {w : ℂ | W - 1 < w.re} := by simp [w₀]
    filter_upwards [hop.mem_nhds hmem] with w hw using hlocal w hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ w₀) hev
    (mem_univ w)

/-- **Integral representation of a product of reciprocal Gamma functions.** If
`Re (u + v) > 2`, then `1 / (Γ(u) Γ(v))` is the normalized integral of
`reciprocalGammaKernel u v`. -/
theorem inv_Gamma_mul_inv_Gamma_eq_integral_cos_cpow {u v : ℂ} (h : 2 < (u + v).re) :
    (Gamma u)⁻¹ * (Gamma v)⁻¹ = (2 * (π : ℂ))⁻¹ * ∫ x : ℝ,
        reciprocalGammaKernel u v x := by
  have hα : 0 < (u + v - 2).re := by simp only [add_re, sub_re] at h ⊢; norm_num; linarith
  have := representation_aux (u + v - 2) ((u - v) / 2) hα
  have e1 : (u + v - 2 + 2) / 2 + (u - v) / 2 = u := by ring
  have e2 : (u + v - 2 + 2) / 2 - (u - v) / 2 = v := by ring
  have e3 : u + v - 2 + 1 = u + v - 1 := by ring
  rw [e1, e2, e3] at this
  rw [this, integral_reciprocalGammaKernel]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    (reciprocalGammaKernel_of_mem u v hx).symm

/-- Translating the parameters multiplies the kernel by an exponential. -/
theorem reciprocalGammaKernel_add_sub (u v : ℂ) (t : ℂ) (x : ℝ) :
    reciprocalGammaKernel (u + t) (v - t) x =
      reciprocalGammaKernel u v x * cexp (I * x * t) := by
  by_cases hx : x ∈ Ioo (-π) π
  · simp only [reciprocalGammaKernel_of_mem _ _ hx]
    rw [show u + t + (v - t) = u + v by ring,
      show I * x * ((u + t - (v - t)) / 2) = I * x * ((u - v) / 2) + I * x * t by ring,
      exp_add]
    ring
  · simp [hx]

private noncomputable def cosCutoff (x : ℝ) : ℝ :=
  if x ∈ Icc (-π) π then 2 * Real.cos (x / 2) else 0

private lemma continuous_cosCutoff : Continuous cosCutoff := by
  refine continuous_if (fun x hx ↦ ?_) (by fun_prop) (by fun_prop)
  -- The continuity criterion for piecewise functions gives membership in the frontier,
  -- but `frontier_Icc` needs that membership before it can rewrite the hypothesis.
  change x ∈ frontier (Icc (-π) π) at hx
  rw [frontier_Icc (by linarith [Real.pi_pos])] at hx
  rcases hx with hx | hx
  · subst hx; simp [neg_div]
  · have : x = π := hx
    subst this; simp

private lemma continuous_cosCutoff_cpow (β : ℂ) (hpos : 0 < β.re) :
    Continuous (fun x : ℝ ↦ ((cosCutoff x : ℝ) : ℂ) ^ β) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hqx : 0 ≤ cosCutoff x := by
    dsimp [cosCutoff]
    split_ifs with hx
    · have : 0 ≤ Real.cos (x / 2) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor <;> linarith [hx.1, hx.2]
      linarith
    · rfl
  by_cases h0 : cosCutoff x = 0
  · have hc := continuousAt_cpow_zero_of_re_pos hpos
    have hp : ContinuousAt (fun y : ℝ ↦ (((cosCutoff y : ℝ) : ℂ), β)) x :=
      (continuous_ofReal.comp continuous_cosCutoff).continuousAt.prodMk continuousAt_const
    have hp0 : (((cosCutoff x : ℝ) : ℂ), β) = ((0 : ℂ), β) := by simp [h0]
    rw [← hp0] at hc
    exact hc.comp (f := fun y : ℝ ↦ (((cosCutoff y : ℝ) : ℂ), β)) hp
  · exact ContinuousAt.cpow (continuous_ofReal.comp continuous_cosCutoff).continuousAt
      continuousAt_const
      (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hqx (Ne.symm h0)))

/-- The reciprocal Gamma kernel is continuous when `Re (u + v) > 2`. -/
theorem continuous_reciprocalGammaKernel {u v : ℂ} (h : 2 < (u + v).re) :
    Continuous (reciprocalGammaKernel u v) := by
  have heq : reciprocalGammaKernel u v = fun x ↦
      ((cosCutoff x : ℝ) : ℂ) ^ (u + v - 2) *
        cexp (I * x * ((u - v) / 2)) / Gamma (u + v - 1) := by
    funext x
    have hne : u + v - 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [add_re, sub_re, zero_re] at this h
      norm_num at this
      linarith
    by_cases hx : x ∈ Ioo (-π) π
    · have hx' : x ∈ Icc (-π) π := Ioo_subset_Icc_self hx
      simp only [reciprocalGammaKernel_of_mem _ _ hx, cosCutoff, ite_eq_left hx']
    · rw [reciprocalGammaKernel_of_notMem _ _ hx]
      have hq0 : cosCutoff x = 0 := by
        dsimp [cosCutoff]
        split_ifs with hx'
        · have : x = -π ∨ x = π := by
            simp only [mem_Ioo, not_and_or, not_lt] at hx
            simp only [mem_Icc] at hx'
            rcases hx with hx | hx
            · left; linarith
            · right; linarith
          rcases this with rfl | rfl <;> simp [neg_div]
        · rfl
      simp [hq0, zero_cpow hne]
  rw [heq]
  have hpos : 0 < (u + v - 2).re := by
    simp only [add_re] at h
    simp only [sub_re]
    norm_num
    linarith
  have hcont : Continuous (fun x : ℝ ↦ ((cosCutoff x : ℝ) : ℂ) ^ (u + v - 2)) :=
    continuous_cosCutoff_cpow (u + v - 2) hpos
  exact (hcont.mul (by fun_prop)).div_const _

/-- The reciprocal Gamma kernel is integrable when `Re (u + v) > 2`. -/
theorem integrable_reciprocalGammaKernel {u v : ℂ} (h : 2 < (u + v).re) :
    Integrable (reciprocalGammaKernel u v) := by
  apply (continuous_reciprocalGammaKernel h).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := -π) (b := π))
  intro x hx
  exact reciprocalGammaKernel_of_notMem _ _ fun h' ↦ hx (Ioo_subset_Icc_self h')

private def pair (a c : ℂ) (t : ℝ) : ℂ := (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹

private lemma pair_neg (a c : ℂ) (t : ℝ) : pair a c (-t) = pair c a t := by
  simp only [pair, ofReal_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private lemma continuous_inv_Gamma : Continuous (fun z : ℂ ↦ (Gamma z)⁻¹) :=
  differentiable_one_div_Gamma.continuous

private lemma continuous_pair (a c : ℂ) : Continuous (pair a c) := by
  unfold pair
  exact (continuous_inv_Gamma.comp (by fun_prop)).mul (continuous_inv_Gamma.comp (by fun_prop))

private lemma exists_uniform_pair (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
        ‖pair a c t‖ ≤ C * |t| ^ (1 - (a + c).re) ∧
        ‖pair a c (-t)‖ ≤ C * |t| ^ (1 - (a + c).re) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_inv_Gamma_add_ofReal_le R hR
  obtain ⟨C₂, _, h₂⟩ := exists_norm_inv_Gamma_sub_ofReal_le R hR
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have key : ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 ≤ t →
        ‖pair a c t‖ ≤ C * C * |t| ^ (1 - (a + c).re) := by
    intro a c ha hc t ht
    have ht0 : 0 < t := by linarith
    rw [pair, norm_mul, abs_of_pos ht0, Real.rpow_def_of_pos ht0]
    calc ‖(Gamma (a + t))⁻¹‖ * ‖(Gamma (c - t))⁻¹‖
        ≤ (C * Real.exp (-(t * Real.log t - t + (a.re - 1 / 2) * Real.log t))) *
          (C * Real.exp (t * Real.log t - t + (1 / 2 - c.re) * Real.log t)) := by
            gcongr
            · exact ((h₁ a ha t (by linarith)).trans
                (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos _).le))
            · exact ((h₂ c hc t ht).trans
                (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos _).le))
      _ = C * C * Real.exp (Real.log t * (1 - (a + c).re)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            congr 2
            simp only [add_re]
            ring
  refine ⟨C * C, mul_nonneg hC hC, fun a c ha hc t ht ↦ ⟨key a c ha hc t ht, ?_⟩⟩
  rw [pair_neg, add_comm a c]
  exact key c a hc ha t ht

private lemma exists_uniform_pair_abs (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 < |t| →
        ‖pair a c t‖ ≤ C * |t| ^ (1 - (a + c).re) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_pair R hR
  refine ⟨C, hC, ?_⟩
  intro a c ha hc t ht
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    simpa [abs_of_nonneg h0] using (hb a c ha hc t ht.le).1
  · rw [abs_of_neg h0] at ht ⊢
    have := (hb a c ha hc (-t) ht.le).2
    simpa [abs_of_neg h0] using this

/-- An integrable function on the line that is constant on a compact interval and a power on
each tail. -/
def intervalPowerMajorant (T K C p : ℝ) (t : ℝ) : ℝ :=
  (Icc (-T) T).indicator (fun _ ↦ K) t +
    ((Ioi T).indicator (fun s : ℝ ↦ C * s ^ p) t +
      (Ioi T).indicator (fun s : ℝ ↦ C * s ^ p) (-t))

/-- The interval-and-power majorant is integrable on the real line. -/
theorem integrable_intervalPowerMajorant {T K C p : ℝ} (hT : 0 < T) (hp : p < -1) :
    Integrable (intervalPowerMajorant T K C p) := by
  have h1 : Integrable ((Icc (-T) T).indicator (fun _ : ℝ ↦ K)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have h2 : Integrable ((Ioi T).indicator (fun s : ℝ ↦ C * s ^ p)) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt hp hT).const_mul C
  exact h1.add (h2.add h2.comp_neg)

/-- A value bounded on the central interval and on the tails is bounded by the majorant. -/
theorem le_intervalPowerMajorant {T K C p : ℝ} {y t : ℝ} (hT : 0 ≤ T)
    (hK : |t| ≤ T → y ≤ K)
    (hC : T < |t| → y ≤ C * |t| ^ p) : y ≤ intervalPowerMajorant T K C p t := by
  unfold intervalPowerMajorant
  by_cases ht : |t| ≤ T
  · have hm : t ∈ Icc (-T) T := abs_le.mp ht
    have h2 : t ∉ Ioi T := by simp only [mem_Ioi, not_lt]; exact (abs_le.mp ht).2
    have h3 : -t ∉ Ioi T := by
      simp only [mem_Ioi, not_lt]; linarith [(abs_le.mp ht).1]
    simp only [indicator_of_mem hm, indicator_of_notMem h2, indicator_of_notMem h3, add_zero]
    exact hK ht
  · have ht' : T < |t| := lt_of_not_ge ht
    have hm : t ∉ Icc (-T) T := fun h ↦ ht (abs_le.mpr h)
    rcases le_or_gt 0 t with h0 | h0
    · have h2 : t ∈ Ioi T := by simpa [abs_of_nonneg h0] using ht'
      have h3 : -t ∉ Ioi T := by
        simp only [mem_Ioi] at h2 ⊢; linarith
      simp only [indicator_of_notMem hm, indicator_of_mem h2, indicator_of_notMem h3,
        zero_add, add_zero]
      simpa [abs_of_nonneg h0] using hC ht'
    · have h3 : -t ∈ Ioi T := by simpa [abs_of_neg h0] using ht'
      have h2 : t ∉ Ioi T := by
        simp only [mem_Ioi] at h3 ⊢; linarith
      simp only [indicator_of_notMem hm, indicator_of_notMem h2, indicator_of_mem h3,
        zero_add]
      simpa [abs_of_neg h0] using hC ht'

private lemma integrable_pair {a c : ℂ} (h : 2 < (a + c).re) : Integrable (pair a c) := by
  let R := ‖a‖ + ‖c‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨C, _, hb⟩ := exists_uniform_pair_abs R hR
  let T := 2 * (R + 1) + 2
  have hT : 0 < T := by positivity
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (continuous_pair a c).continuousOn
  refine Integrable.mono' (integrable_intervalPowerMajorant (T := T) (K := max K 0) (C := C)
    (p := 1 - (a + c).re) hT (by linarith)) (continuous_pair a c).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ le_intervalPowerMajorant hT.le ?_ ?_
  · intro ht
    exact (hK t (abs_le.mp ht)).trans (le_max_left _ _)
  · intro ht
    have ha : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg c]
    have hc : ‖c‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
    exact hb a c ha hc t ht

private lemma pair_eq_integral {a c : ℂ} (h : 2 < (a + c).re) (t : ℝ) :
    pair a c t = (2 * (π : ℂ))⁻¹ *
      ∫ x : ℝ, reciprocalGammaKernel a c x * cexp (I * x * t) := by
  have h' : 2 < (a + t + (c - t)).re := by convert h using 2; ring
  rw [pair, inv_Gamma_mul_inv_Gamma_eq_integral_cos_cpow h']
  simp_rw [reciprocalGammaKernel_add_sub]

private lemma fourier_kernel {a c : ℂ} (h : 2 < (a + c).re) (w : ℝ) :
    𝓕 (reciprocalGammaKernel a c) w = (2 * (π : ℂ)) * pair a c (-(2 * π) * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, pair_eq_integral h, ← mul_assoc]
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_inv_cancel₀ hπ, one_mul]
  congr 1
  funext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- Fourier inversion recovers the kernel from the product of reciprocal Gamma functions. -/
private lemma integral_pair_mul_exp {a c : ℂ} (h : 2 < (a + c).re) (y : ℝ) :
    (∫ t : ℝ, pair a c t * cexp (I * y * t)) = reciprocalGammaKernel a c (-y) := by
  let F := reciprocalGammaKernel a c
  have hF : Integrable F := integrable_reciprocalGammaKernel h
  have h2π : (-(2 * π) : ℝ) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hFF : Integrable (𝓕 F) := by
    have heq : 𝓕 F = fun w ↦ (2 * (π : ℂ)) * pair a c (-(2 * π) * w) :=
      funext (fourier_kernel h)
    rw [heq]
    exact ((integrable_pair h).comp_mul_left' h2π).const_mul _
  have hinv := hF.fourierInv_fourier_eq hFF
    ((continuous_reciprocalGammaKernel h).continuousAt (x := -y))
  rw [show reciprocalGammaKernel a c (-y) = 𝓕⁻ (𝓕 F) (-y) from hinv.symm,
    Real.fourierInv_eq']
  simp_rw [F, fourier_kernel h, smul_eq_mul]
  let H : ℝ → ℂ := fun t ↦ pair a c t * cexp (I * y * t)
  have hscale := Measure.integral_comp_mul_left H (-(2 * π))
  have heq : (fun w : ℝ ↦
      cexp (↑(2 * π * (inner ℝ w (-y))) * I) * ((2 * (π : ℂ)) * pair a c (-(2 * π) * w))) =
      fun w ↦ (2 * (π : ℂ)) * H (-(2 * π) * w) := by
    funext w
    have hi : (inner ℝ w (-y)) = w * -y := by simp [mul_comm]
    rw [hi]
    dsimp [H]
    have hexp : ((2 * π * (w * -y) : ℝ) : ℂ) * I =
        I * y * ((-(2 * π) * w : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp]
    ring
  rw [heq, integral_const_mul, hscale]
  have habs : |(-(2 * π) : ℝ)⁻¹| = (2 * π)⁻¹ := by
    rw [inv_neg, abs_neg, abs_of_pos (by positivity)]
  rw [habs, real_smul]
  push_cast
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- If `Re (a + c) > 2`, the product `1 / (Γ(a + t) Γ(c - t))` is integrable over the real
    line. -/
theorem integrable_inv_Gamma_add_mul_inv_Gamma_sub {a c : ℂ} (h : 2 < (a + c).re) :
    Integrable (fun t : ℝ ↦ (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) :=
  integrable_pair h

/-- Uniform polynomial decay of a product of two reciprocal Gamma functions. -/
theorem exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : ℂ, ‖a‖ ≤ R → ‖c‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 < |t| →
        ‖(Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹‖ ≤ C * |t| ^ (1 - (a + c).re) :=
  exists_uniform_pair_abs R hR

/-- Translating the real variable multiplies the integral kernel by an exponential. -/
theorem inv_Gamma_add_mul_inv_Gamma_sub_eq_integral {a c : ℂ} (h : 2 < (a + c).re) (t : ℝ) :
    (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹ = (2 * (π : ℂ))⁻¹ *
      ∫ x : ℝ, reciprocalGammaKernel a c x * cexp (I * x * t) :=
  pair_eq_integral h t

/-- The Fourier transform of the reciprocal Gamma kernel. -/
theorem fourier_reciprocalGammaKernel {a c : ℂ} (h : 2 < (a + c).re) (w : ℝ) :
    𝓕 (reciprocalGammaKernel a c) w =
      (2 * (π : ℂ)) * ((Gamma (a + ((-(2 * π) * w : ℝ) : ℂ)))⁻¹ *
        (Gamma (c - ((-(2 * π) * w : ℝ) : ℂ)))⁻¹) :=
  fourier_kernel h w

/-- The integral of two reciprocal Gamma functions against an exponential recovers the kernel. -/
theorem integral_inv_Gamma_add_mul_inv_Gamma_sub_mul_cexp {a c : ℂ}
    (h : 2 < (a + c).re) (y : ℝ) :
    (∫ t : ℝ, ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) * cexp (I * y * t)) =
      reciprocalGammaKernel a c (-y) :=
  integral_pair_mul_exp h y

end Complex

