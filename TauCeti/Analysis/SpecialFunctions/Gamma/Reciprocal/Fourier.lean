/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexPower
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Pow
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Horizontal

/-!
# An integral representation of a product of two reciprocal Gamma functions

For complex parameters `u` and `v` with `Re (u + v) > 1`, the product
`1 / (Γ(u) Γ(v))` is the integral over `(-π, π)` of a power of `2 cos (x / 2)` against an
exponential. Equivalently, this gives the inverse Fourier transform of that compactly supported
function. This is the representation underlying Ramanujan's integral of four reciprocal Gamma
functions.

## Main results

* `Complex.inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel`: the integral representation.
* `Complex.inv_Gamma_add_mul_inv_Gamma_sub_eq_integral`: the translated integral representation.
* `Complex.support_reciprocalGammaKernel_subset`, `Complex.hasCompactSupport_reciprocalGammaKernel`
  and `Complex.reciprocalGammaKernel_neg`: support and reflection of the kernel.
* `Complex.integrable_reciprocalGammaKernel`: integrability of the kernel when
  `Re (u + v) > 1`.
* `Complex.fourier_reciprocalGammaKernel`: the Fourier transform of the kernel.
* `Complex.integrable_inv_Gamma_add_mul_inv_Gamma_sub`: integrability of the product of reciprocal
  Gamma functions along the real line when `Re (a + c) > 2`.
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

private lemma cos_half_pos {x : ℝ} (hx : x ∈ Ioo (-π) π) : 0 < Real.cos (x / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hx.1, hx.2]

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
    (intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).mpr (by
      simp only [sub_re, one_re]; linarith)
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
      mul_left_comm, integral_Ioo_cexp_I_mul _ (hne n),
      show (π : ℂ) * (lam + n) = π * lam + n * π by ring, sin_add_nat_mul_pi]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hne n]
  exact (hA.mul_left _).unique (((hB.mul_left _).congr_fun fun n ↦ hterm n))

/-- The sum of the endpoint powers that controls functions singular at `±π`. -/
private lemma integrableOn_boundary_rpow {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦
      (2 : ℝ) ^ p + π ^ (-p) * ((π - x) ^ p + (π + x) ^ p)) (Ioo (-π) π) := by
  have hplus : IntegrableOn (fun x : ℝ ↦ (π + x) ^ p) (Ioo (-π) π) := by
    have h := (TauCeti.integrableOn_Ioo_sub_rpow_iff (a := -π) (b := π) (s := p)
      (by linarith [Real.pi_pos])).mpr hp
    simpa only [sub_neg_eq_add, add_comm] using h
  have hminus : IntegrableOn (fun x : ℝ ↦ (π - x) ^ p) (Ioo (-π) π) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * π) (r := p) hp
    have h' := h.comp_sub_left π
    rw [show π - 2 * π = -π by ring, sub_zero] at h'
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp h'.symm
  have hc : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ) ^ p) (Ioo (-π) π) :=
    integrableOn_const (by simp)
  exact hc.add ((hminus.add hplus).const_mul _)

/-- A number between `cos (x / 2)` and `2`, with `x ∈ (-π, π)`, has bounded powers. -/
private lemma rpow_le_boundary {x q : ℝ} (hx : x ∈ Ioo (-π) π)
    (hlow : Real.cos (x / 2) ≤ q) (hup : q ≤ 2) (p : ℝ) :
    q ^ p ≤ (2 : ℝ) ^ p + π ^ (-p) * ((π - x) ^ p + (π + x) ^ p) := by
  have hp1 : 0 ≤ π - x := by linarith [hx.2]
  have hp2 : 0 ≤ π + x := by linarith [hx.1]
  have ha : 0 ≤ (π - x) ^ p := Real.rpow_nonneg hp1 _
  have hb : 0 ≤ (π + x) ^ p := Real.rpow_nonneg hp2 _
  have hπ : 0 ≤ π ^ (-p) := Real.rpow_nonneg Real.pi_pos.le _
  have htwo : 0 ≤ (2 : ℝ) ^ p := by positivity
  have hq : 0 ≤ q := (cos_half_pos hx).le.trans hlow
  by_cases hpos : 0 ≤ p
  · have h1 := Real.rpow_le_rpow hq hup hpos
    have h2 := mul_nonneg hπ (add_nonneg ha hb)
    linarith
  · have habs : |x| < π := abs_lt.mpr hx
    have hd : 0 < π - |x| := sub_pos.mpr habs
    have hs := Real.mul_le_sin (x := (π - |x|) / 2) (by linarith)
      (by linarith [abs_nonneg x])
    have he : Real.sin ((π - |x|) / 2) = Real.cos (x / 2) := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (x / 2)]
      congr 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [he] at hs
    have hcos : (π - |x|) / π ≤ Real.cos (x / 2) := by
      convert hs using 1
      ring
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hd Real.pi_pos)
      (hcos.trans hlow) (le_of_not_ge hpos)
    rw [Real.div_rpow hd.le Real.pi_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg Real.pi_pos.le] at h1
    have hend : (π - |x|) ^ p ≤ (π - x) ^ p + (π + x) ^ p := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h, sub_neg_eq_add]; linarith
    have h2 := mul_le_mul_of_nonneg_left hend hπ
    linarith [mul_comm ((π - |x|) ^ p) (π ^ (-p))]

/-- Rotating by half the angle gives a lower bound for the points inside the circle. -/
private lemma cos_half_le_norm_one_add_mul_exp {r x : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ Ioo (-π) π) :
    Real.cos (x / 2) ≤ ‖1 + (r : ℂ) * cexp (I * x)‖ := by
  let e : ℂ := cexp (((-(x / 2) : ℝ) : ℂ) * I)
  have he : (1 + (r : ℂ) * cexp (I * x)) * e =
      cexp (((-(x / 2) : ℝ) : ℂ) * I) +
        (r : ℂ) * cexp (((x / 2 : ℝ) : ℂ) * I) := by
    dsimp [e]
    rw [add_mul, one_mul, mul_assoc, ← exp_add]
    congr 3
    push_cast
    ring
  have hn : ‖(1 + (r : ℂ) * cexp (I * x)) * e‖ = ‖1 + (r : ℂ) * cexp (I * x)‖ := by
    dsimp [e]
    rw [norm_mul, norm_exp]
    simp
  rw [← hn, he]
  refine le_trans ?_ (re_le_norm _)
  simp only [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]
  nlinarith [mul_nonneg hr (cos_half_pos hx).le]

private def approxSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 1)

private lemma tendsto_approx : Tendsto approxSeq atTop (𝓝 1) := by
  unfold approxSeq
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma approx_bounds (k : ℕ) : 0 ≤ approxSeq k ∧ approxSeq k < 1 := by
  unfold approxSeq
  have h : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have h' : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  constructor <;> linarith

private lemma tendsto_integral_circle_boundary (α lam : ℂ) (hα : -1 < α.re) :
    Tendsto
      (fun k ↦ ∫ x in Ioo (-π) π,
        (1 + (approxSeq k : ℂ) * cexp (I * x)) ^ α * cexp (I * lam * x)) atTop
      (𝓝 (∫ x in Ioo (-π) π, (1 + cexp (I * x)) ^ α * cexp (I * lam * x))) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ ((2 : ℝ) ^ α.re + π ^ (-α.re) * ((π - x) ^ α.re + (π + x) ^ α.re)) *
      Real.exp (π * |α.im|) * Real.exp (π * |lam.im|))
    (fun k ↦ by fun_prop)
    (((integrableOn_boundary_rpow hα).mul_const _).mul_const _) ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]
    refine mul_le_mul ?_ (norm_cexp_I_mul_le hx) (norm_nonneg _) ?_
    · refine (norm_cpow_le_mul_exp _ α).trans ?_
      gcongr
      apply rpow_le_boundary hx
        (cos_half_le_norm_one_add_mul_exp (approx_bounds k).1 hx)
      calc ‖1 + (approxSeq k : ℂ) * cexp (I * x)‖
          ≤ ‖(1 : ℂ)‖ + ‖(approxSeq k : ℂ) * cexp (I * x)‖ := norm_add_le _ _
        _ = 1 + approxSeq k := by simp [norm_exp, abs_of_nonneg (approx_bounds k).1]
        _ ≤ 2 := by linarith [(approx_bounds k).2]
    · have h := (Real.rpow_nonneg (cos_half_pos hx).le α.re).trans
        (rpow_le_boundary hx le_rfl (by linarith [Real.cos_le_one (x / 2)]) α.re)
      exact mul_nonneg h (Real.exp_pos _).le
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
      have := ((continuous_ofReal.tendsto 1).comp tendsto_approx).mul_const (cexp (I * x))
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add this
    exact (((ContinuousAt.cpow (f := fun z : ℂ ↦ z) (g := fun _ ↦ α) continuousAt_id
        continuousAt_const hslit).tendsto.comp ht)).mul_const _

private lemma tendsto_integral_unitInterval_boundary (α lam : ℂ) (hα : -1 < α.re)
    (hlam : 0 < lam.re) :
    Tendsto
      (fun k ↦ ∫ s in Ioo (0 : ℝ) 1,
        (s : ℂ) ^ (lam - 1) * (1 - (approxSeq k : ℂ) * s) ^ α) atTop
      (𝓝 (∫ s in Ioo (0 : ℝ) 1, (s : ℂ) ^ (lam - 1) * (1 - (s : ℂ)) ^ α)) := by
  have hβ : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (lam - 1) * (1 - (s : ℂ)) ^ α)
      (Ioo 0 1) := by
    have h := betaIntegral_convergent (u := lam) (v := α + 1) hlam (by simp; linarith)
    have h' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
    simpa using h'
  have hint : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (lam - 1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).mpr (by simp; linarith)
  refine tendsto_integral_of_dominated_convergence
    (fun s ↦ ‖(s : ℂ) ^ (lam - 1)‖ * (2 : ℝ) ^ α.re +
      ‖(s : ℂ) ^ (lam - 1) * (1 - (s : ℂ)) ^ α‖)
    (fun k ↦ by fun_prop) ((hint.norm.mul_const _).add hβ.norm) ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpos : 0 < 1 - approxSeq k * s := by
      have := (approx_bounds k).1; have := (approx_bounds k).2; nlinarith [hs.1, hs.2]
    have heq : (1 - (approxSeq k : ℂ) * s) =
        ((1 - approxSeq k * s : ℝ) : ℂ) := by push_cast; ring
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have he1 : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, he1, norm_cpow_eq_rpow_re_of_pos hs1, heq,
      norm_cpow_eq_rpow_re_of_pos hpos, norm_cpow_eq_rpow_re_of_pos hs.1]
    have hsn : 0 ≤ s ^ (lam - 1).re := Real.rpow_nonneg hs.1.le _
    have h1 : 0 ≤ s ^ (lam - 1).re * (2 : ℝ) ^ α.re := by positivity
    have h2 : 0 ≤ s ^ (lam - 1).re * (1 - s) ^ α.re := by
      have := Real.rpow_nonneg hs1.le α.re
      positivity
    by_cases hp : 0 ≤ α.re
    · have hu : 1 - approxSeq k * s ≤ 2 := by
        nlinarith [(approx_bounds k).1, hs.1]
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hu hp) hsn
      linarith
    · have hl : 1 - s ≤ 1 - approxSeq k * s := by
        nlinarith [(approx_bounds k).2, hs.1]
      have := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs1 hl (le_of_not_ge hp)) hsn
      linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hslit : 1 - (s : ℂ) ∈ slitPlane := by
      rw [show 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith [hs.2])
    have ht : Tendsto (fun k ↦ 1 - (approxSeq k : ℂ) * s) atTop (𝓝 (1 - (s : ℂ))) := by
      have := ((continuous_ofReal.tendsto 1).comp tendsto_approx).mul_const (s : ℂ)
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub this
    exact (((ContinuousAt.cpow (f := fun z : ℂ ↦ z) (g := fun _ ↦ α) continuousAt_id
        continuousAt_const hslit).tendsto.comp ht)).const_mul _

/-- The representation under the additional restriction `Re lam > 0`. -/
private lemma integral_boundary (α lam : ℂ) (hα : -1 < α.re) (hlam : 0 < lam.re) :
    (2 * (π : ℂ))⁻¹ *
        (∫ x in Ioo (-π) π, (1 + cexp (I * x)) ^ α * cexp (I * lam * x)) =
      Gamma (α + 1) * (Gamma (1 - lam))⁻¹ * (Gamma (lam + α + 1))⁻¹ := by
  have hL := tendsto_integral_circle_boundary α lam hα
  have hR := tendsto_integral_unitInterval_boundary α lam hα hlam
  have hleft := hL.const_mul (2 * (π : ℂ))⁻¹
  have hright := hR.const_mul (sin (π * lam) / π)
  have heq := tendsto_nhds_unique hleft
    (hright.congr fun k ↦ (integral_disc α lam hlam (approx_bounds k).1 (approx_bounds k).2).symm)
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

/-- The reciprocal Gamma kernel is supported in the open interval `(-π, π)`. -/
theorem support_reciprocalGammaKernel_subset (u v : ℂ) :
    Function.support (reciprocalGammaKernel u v) ⊆ Ioo (-π) π := by
  intro x hx
  by_contra h
  exact hx (reciprocalGammaKernel_of_notMem u v h)

/-- The reciprocal Gamma kernel has compact support. -/
theorem hasCompactSupport_reciprocalGammaKernel (u v : ℂ) :
    HasCompactSupport (reciprocalGammaKernel u v) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -π) (b := π)) fun x hx ↦ ?_
  exact Function.notMem_support.mp fun h ↦
    hx (Ioo_subset_Icc_self (support_reciprocalGammaKernel_subset u v h))

/-- Reflecting the argument of the reciprocal Gamma kernel swaps its two parameters. -/
theorem reciprocalGammaKernel_neg (u v : ℂ) (x : ℝ) :
    reciprocalGammaKernel u v (-x) = reciprocalGammaKernel v u x := by
  by_cases hx : x ∈ Ioo (-π) π
  · have hx' : -x ∈ Ioo (-π) π := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [reciprocalGammaKernel_of_mem _ _ hx', reciprocalGammaKernel_of_mem _ _ hx,
      show v + u = u + v by ring, neg_div, Real.cos_neg]
    congr 3
    push_cast
    ring
  · have hx' : -x ∉ Ioo (-π) π := fun h ↦
      hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hx, hx']

private lemma integral_reciprocalGammaKernel (u v : ℂ) :
    (∫ x : ℝ, reciprocalGammaKernel u v x) = ∫ x in Ioo (-π) π,
      reciprocalGammaKernel u v x := by
  rw [← integral_indicator measurableSet_Ioo,
    Set.indicator_eq_self.mpr (support_reciprocalGammaKernel_subset u v)]

private lemma analyticOnNhd_integral_cos_cpow (α : ℂ) (hα : -1 < α.re) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ x in Ioo (-π) π,
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α * cexp (I * x * w) / Gamma (α + 1)) univ := by
  refine TauCeti.analyticOnNhd_integral_of_dominated isOpen_univ
    (fun w _ ↦ by fun_prop) ?_ ?_
  · intro w _
    refine ⟨Metric.ball w 1, Metric.ball_mem_nhds w one_pos,
      fun x ↦ ((2 : ℝ) ^ α.re + π ^ (-α.re) * ((π - x) ^ α.re + (π + x) ^ α.re)) *
        Real.exp (π * (‖w‖ + 1)) / ‖Gamma (α + 1)‖,
      ((integrableOn_boundary_rpow hα).mul_const _).div_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx y hy
    rw [norm_div, norm_mul]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine mul_le_mul ?_ ?_ (norm_nonneg _) ?_
    · rw [norm_cpow_eq_rpow_re_of_pos (by linarith [cos_half_pos hx])]
      apply rpow_le_boundary hx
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
    · exact (Real.rpow_nonneg (cos_half_pos hx).le α.re).trans
        (rpow_le_boundary hx le_rfl (by linarith [Real.cos_le_one (x / 2)]) α.re)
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

private lemma representation_aux (α w : ℂ) (hα : -1 < α.re) :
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
`Re (u + v) > 1`, then `1 / (Γ(u) Γ(v))` is the normalized integral of
`reciprocalGammaKernel u v`. -/
theorem inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel {u v : ℂ} (h : 1 < (u + v).re) :
    (Gamma u)⁻¹ * (Gamma v)⁻¹ = (2 * (π : ℂ))⁻¹ * ∫ x : ℝ,
        reciprocalGammaKernel u v x := by
  have hα : -1 < (u + v - 2).re := by simp only [add_re, sub_re] at h ⊢; norm_num; linarith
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
  · obtain rfl : x = π := Set.mem_singleton_iff.mp hx
    simp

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
    (continuous_ofReal_cpow_const hpos).comp continuous_cosCutoff
  exact (hcont.mul (by fun_prop)).div_const _

/-- The reciprocal Gamma kernel is integrable when `Re (u + v) > 1`. -/
theorem integrable_reciprocalGammaKernel {u v : ℂ} (h : 1 < (u + v).re) :
    Integrable (reciprocalGammaKernel u v) := by
  have hα : -1 < (u + v - 2).re := by
    simp only [add_re, sub_re] at h ⊢
    norm_num
    linarith
  have hm : Measurable (reciprocalGammaKernel u v) := by
    unfold reciprocalGammaKernel
    apply Measurable.ite measurableSet_Ioo
    · fun_prop
    · fun_prop
  rw [← Set.indicator_eq_self.mpr (support_reciprocalGammaKernel_subset u v),
    integrable_indicator_iff measurableSet_Ioo]
  refine Integrable.mono'
    ((((integrableOn_boundary_rpow hα).mul_const (Real.exp (π * |((u - v) / 2).im|)))).div_const
      ‖Gamma (u + v - 1)‖) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [reciprocalGammaKernel_of_mem _ _ hx, norm_div, norm_mul]
  have he : cexp (I * ↑x * ((u - v) / 2)) = cexp (I * ((u - v) / 2) * ↑x) := by ring_nf
  rw [he, norm_cpow_eq_rpow_re_of_pos (by linarith [cos_half_pos hx])]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine mul_le_mul ?_ (norm_cexp_I_mul_le hx) (norm_nonneg _) ?_
  · apply rpow_le_boundary hx
    · linarith [cos_half_pos hx]
    · linarith [Real.cos_le_one (x / 2)]
  · exact (Real.rpow_nonneg (cos_half_pos hx).le (u + v - 2).re).trans
      (rpow_le_boundary hx le_rfl (by linarith [Real.cos_le_one (x / 2)]) (u + v - 2).re)

/-- If `Re (a + c) > 2`, the product `1 / (Γ(a + t) Γ(c - t))` is integrable over the real
line. -/
theorem integrable_inv_Gamma_add_mul_inv_Gamma_sub {a c : ℂ} (h : 2 < (a + c).re) :
    Integrable (fun t : ℝ ↦ (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) := by
  let R := ‖a‖ + ‖c‖
  obtain ⟨C, _, hb⟩ := exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le R
  let T := 2 * (R + 1) + 2
  have hcont : Continuous (fun t : ℝ ↦ (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) :=
    (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.continuous.comp (by fun_prop))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  obtain ⟨M, hM, hbound⟩ := TauCeti.exists_integrable_bound_of_central_of_rpow
    (T := T) (K := K) (C := C) (p := 1 - (a + c).re)
    (by dsimp [T, R]; linarith [norm_nonneg a, norm_nonneg c]) (by linarith)
  refine hM.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ hbound _ t ?_ ?_)
  · intro ht
    exact hK t (abs_le.mp ht)
  · intro ht
    have ha : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg c]
    have hc : ‖c‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
    exact hb a c ha hc t ht

/-- If `Re (a + c) > 1`, `1 / (Γ(a + t) Γ(c - t))` is `(2π)⁻¹` times the integral of
`reciprocalGammaKernel a c` against `exp (i x t)`. -/
theorem inv_Gamma_add_mul_inv_Gamma_sub_eq_integral {a c : ℂ} (h : 1 < (a + c).re) (t : ℝ) :
    (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹ = (2 * (π : ℂ))⁻¹ *
      ∫ x : ℝ, reciprocalGammaKernel a c x * cexp (I * x * t) := by
  have h' : 1 < (a + t + (c - t)).re := by convert h using 2; ring
  rw [inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel h']
  simp_rw [reciprocalGammaKernel_add_sub]

/-- The Fourier transform of the reciprocal Gamma kernel. -/
theorem fourier_reciprocalGammaKernel {a c : ℂ} (h : 1 < (a + c).re) (w : ℝ) :
    𝓕 (reciprocalGammaKernel a c) w =
      (2 * (π : ℂ)) * ((Gamma (a + ((-(2 * π) * w : ℝ) : ℂ)))⁻¹ *
        (Gamma (c - ((-(2 * π) * w : ℝ) : ℂ)))⁻¹) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    inv_Gamma_add_mul_inv_Gamma_sub_eq_integral h, ← mul_assoc]
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_inv_cancel₀ hπ, one_mul]
  congr 1
  funext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The integral of two reciprocal Gamma functions against an exponential recovers the kernel. -/
theorem integral_inv_Gamma_add_mul_inv_Gamma_sub_mul_cexp {a c : ℂ}
    (h : 2 < (a + c).re) (y : ℝ) :
    (∫ t : ℝ, ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) * cexp (I * y * t)) =
      reciprocalGammaKernel a c (-y) := by
  let F := reciprocalGammaKernel a c
  have h1 : 1 < (a + c).re := by linarith
  have hF : Integrable F := integrable_reciprocalGammaKernel h1
  have h2π : (-(2 * π) : ℝ) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hFF : Integrable (𝓕 F) := by
    have heq : 𝓕 F = fun w ↦ (2 * (π : ℂ)) *
      ((Gamma (a + ((-(2 * π) * w) : ℝ)))⁻¹ * (Gamma (c - ((-(2 * π) * w) : ℝ)))⁻¹) :=
      funext (fun w ↦ fourier_reciprocalGammaKernel h1 w)
    rw [heq]
    exact ((integrable_inv_Gamma_add_mul_inv_Gamma_sub h).comp_mul_left' h2π).const_mul _
  have hinv := hF.fourierInv_fourier_eq hFF
    ((continuous_reciprocalGammaKernel h).continuousAt (x := -y))
  rw [show reciprocalGammaKernel a c (-y) = 𝓕⁻ (𝓕 F) (-y) from hinv.symm,
    Real.fourierInv_eq']
  simp_rw [F, fourier_reciprocalGammaKernel h1, smul_eq_mul]
  let H : ℝ → ℂ := fun t ↦ ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) * cexp (I * y * t)
  have hscale := Measure.integral_comp_mul_left H (-(2 * π))
  have heq : (fun w : ℝ ↦
      cexp (↑(2 * π * (inner ℝ w (-y))) * I) * ((2 * (π : ℂ)) *
        ((Gamma (a + ((-(2 * π) * w) : ℝ)))⁻¹ * (Gamma (c - ((-(2 * π) * w) : ℝ)))⁻¹))) =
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

end Complex
