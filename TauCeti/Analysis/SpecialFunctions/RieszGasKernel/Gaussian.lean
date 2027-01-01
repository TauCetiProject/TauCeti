/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.Analysis.SpecialFunctions.Integrals.Frullani.Exp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.MeasureTheory.Integral.Prod.Marginal
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gaussian representation of the Riesz gas kernel

For `-2 < s` the real representative of the gas kernel is a normalized scale integral of
compensated Gaussians. At radius zero both sides vanish. For `s < 0` the integrand there
is zero. For `0 ≤ s` the scale integral diverges there and its Bochner integral is zero.
For positive exponents the Gamma integral suffices. At zero we subtract a
reference Gaussian to obtain the logarithm. For `-2 < s < 0` we subtract
one to make the integrand integrable at small scales. Both corrections vanish
against mean-zero tests, giving the same paired formula in all three cases.

The test may take values in a real normed space, including the complex numbers. For joint
integrability it suffices that the kernel-weighted test is integrable, with the test vanishing
at any atom at the pole for nonnegative exponents. No separate measurability of the test is
required. The spatial measure is arbitrary. The test vanishes almost everywhere outside
a σ-finite set, so Fubini applies after restriction to that set. In an incomplete target
space both Bochner integrals in the pairing are zero.
-/

public section
noncomputable section
open MeasureTheory Real Set Filter

namespace TauCeti.RieszGasKernel

/-- The constant `c_s = 2π^(-s/2) Γ(1 + s/2)` in the scale representation
`∫₀^∞ compensatedGaussian s ‖x‖ t dt = c_s g_s(x)` for `-2 < s`.
For `s ≠ 0` in this range it is `s` times the Mellin factor `π^(-s/2) Γ(s/2)`,
compensating for the factor `1/s` in the gas kernel. -/
def gaussianConstant (s : ℝ) := π ^ (-(s / 2)) * 2 * Gamma (s / 2 + 1)

/-- Formula for the normalization in the Gaussian representation. -/
theorem gaussianConstant_def (s : ℝ) :
    gaussianConstant s = π ^ (-(s / 2)) * 2 * Gamma (s / 2 + 1) := (rfl)

/-- The normalization at the logarithmic exponent. -/
@[simp] theorem gaussianConstant_zero : gaussianConstant 0 = 2 := by simp [gaussianConstant_def]

/-- The Gaussian normalization is positive for `-2 < s`, including the logarithmic case. -/
theorem gaussianConstant_pos {s : ℝ} (hs : -2 < s) : 0 < gaussianConstant s :=
  mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))

/-- Subtract the constant at zero for negative powers and a fixed reference Gaussian
for the logarithm. Neither subtraction affects a pairing against a mean-zero test. -/
def gaussianOffset (s t : ℝ) : ℝ :=
  if s < 0 then 1 else if s = 0 then exp (-(π * t)) else 0

/-- Formula for the correction at an arbitrary exponent. -/
theorem gaussianOffset_def (s t : ℝ) :
    gaussianOffset s t = (if s < 0 then 1 else if s = 0 then exp (-(π * t)) else 0) := (rfl)

/-- The Gaussian integrand after compensation at the lower endpoint. -/
def compensatedGaussian (s r t : ℝ) : ℝ :=
  t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - gaussianOffset s t)

/-- Negative exponents require subtraction of the constant at zero. -/
@[simp] theorem gaussianOffset_of_neg {s : ℝ} (hs : s < 0) (t : ℝ) : gaussianOffset s t = 1 := by
  simp [gaussianOffset, hs]

/-- The logarithmic reference scale is the unit radius. -/
@[simp] theorem gaussianOffset_zero (t : ℝ) : gaussianOffset 0 t = exp (-(π * t)) := by
  simp [gaussianOffset]

/-- Positive exponents require no correction. -/
@[simp] theorem gaussianOffset_of_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : gaussianOffset s t = 0 := by
  simp [gaussianOffset, hs.not_gt, hs.ne']

/-- The scale weight times the difference from the reference value. -/
theorem compensatedGaussian_apply (s r t : ℝ) :
    compensatedGaussian s r t =
      t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - gaussianOffset s t) := (rfl)

/-- The compensated power integrand for a negative exponent. -/
@[simp] theorem compensatedGaussian_of_neg {s : ℝ} (hs : s < 0) (r t : ℝ) :
    compensatedGaussian s r t =
      t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - 1) := by
  rw [compensatedGaussian_apply, gaussianOffset_of_neg hs]

/-- Frullani integrand for the logarithmic kernel. -/
@[simp] theorem compensatedGaussian_zero (r t : ℝ) :
    compensatedGaussian 0 r t = t⁻¹ * (exp (-(π * r ^ 2 * t)) - exp (-(π * t))) := by
  simp [compensatedGaussian_apply, rpow_neg_one]

/-- The ordinary Gaussian integrand for a positive exponent. -/
@[simp] theorem compensatedGaussian_of_pos {s : ℝ} (hs : 0 < s) (r t : ℝ) :
    compensatedGaussian s r t = t ^ (s / 2 - 1) * exp (-(π * r ^ 2 * t)) := by
  rw [compensatedGaussian_apply, gaussianOffset_of_pos hs, sub_zero]

private theorem compensatedGaussian_eq_neg_of_neg {s : ℝ} (hs : s < 0) (r : ℝ) :
    compensatedGaussian s r = fun t ↦ -(t ^ (-(-s / 2 + 1)) *
      (1 - exp (-((π * r ^ 2 * t) ^ (1 : ℝ))))) := by
  funext t
  rw [compensatedGaussian_of_neg hs, rpow_one, show s / 2 - 1 = -(-s / 2 + 1) by ring]
  ring

/-- Absolute integrability in scale. For `-2 < s`, only nonnegative exponents require
a nonzero radius. -/
theorem integrableOn_compensatedGaussian {s r : ℝ} (hs : -2 < s) (hr : 0 ≤ s → r ≠ 0) :
    IntegrableOn (compensatedGaussian s r) (Ioi 0) := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [compensatedGaussian_eq_neg_of_neg h]
    exact (integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)).neg
  · have hr0 := hr le_rfl
    rw [funext (compensatedGaussian_zero r)]
    exact integrableOn_inv_mul_exp_neg_mul_sub (by positivity) pi_pos
  · have hr0 := hr h.le
    rw [funext (compensatedGaussian_of_pos h r)]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)

-- On (1, ∞) the logarithmic integrand at the pole dominates (1 - exp (-π)) / t.
private theorem not_integrableOn_compensatedGaussian_zero :
    ¬ IntegrableOn (compensatedGaussian 0 0) (Ioi 0) := by
  intro h
  have hc : 0 < 1 - exp (-π) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr pi_pos))
  apply not_integrableOn_Ioi_inv (a := 1)
  refine ((h.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (1 - exp (-π))⁻¹).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 := zero_lt_one.trans ht
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), compensatedGaussian_zero, sq,
    zero_mul, mul_zero, neg_zero, exp_zero]
  rw [le_inv_mul_iff₀ hc, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right pi_pos.le ht.le))) _)
    (by positivity)

variable {E : Type*}

/-- For `-2 < s`, the same scale formula holds for all three kernels.
At radius zero both sides vanish, by the convention for divergent integrals when `0 ≤ s`. -/
theorem integral_compensatedGaussian [SeminormedAddGroup E] {s : ℝ} (hs : -2 < s) (x : E) :
    ∫ t in Ioi (0 : ℝ), compensatedGaussian s ‖x‖ t =
      gaussianConstant s * (gasKernel s x).toReal := by
  rw [gaussianConstant_def]
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [compensatedGaussian_eq_neg_of_neg h, integral_neg,
      integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)]
    rw [gasKernel_of_neg h, EReal.toReal_coe, mul_rpow pi_pos.le (by positivity),
      Real.sq_rpow_div_two (norm_nonneg x) (-s),
      show 1 - -s / 2 / 1 = s / 2 + 1 by ring, neg_div]
    field_simp
  · rw [toReal_gasKernel_zero]
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, integral_undef not_integrableOn_compensatedGaussian_zero, log_zero, neg_zero,
        mul_zero]
    rw [funext (compensatedGaussian_zero ‖x‖),
      integral_Ioi_inv_mul_exp_neg_mul_sub (by positivity) pi_pos,
      log_div pi_pos.ne' (by positivity), log_mul pi_pos.ne' (by positivity), log_pow]
    norm_num
  · rw [funext (compensatedGaussian_of_pos h ‖x‖),
      integral_rpow_mul_exp_neg_pi_mul_Ioi h (norm_nonneg x),
      toReal_gasKernel_of_ne_zero h.ne',
      Gamma_add_one (show s / 2 ≠ 0 by positivity)]
    field_simp

/-- At fixed radius the compensated Gaussian has constant sign in scale, so that
the absolute integral is the absolute value of the signed integral. -/
theorem abs_integral_compensatedGaussian (s r : ℝ) :
    |∫ t in Ioi (0 : ℝ), compensatedGaussian s r t| =
      ∫ t in Ioi (0 : ℝ), |compensatedGaussian s r t| := by
  have hsign : (∀ t ∈ Ioi (0 : ℝ), 0 ≤ compensatedGaussian s r t) ∨
      (∀ t ∈ Ioi (0 : ℝ), compensatedGaussian s r t ≤ 0) := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · right
      intro t (ht : 0 < t)
      rw [compensatedGaussian_of_neg h]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    · rcases le_total (π * r ^ 2) π with hr | hr
      · left
        intro t (ht : 0 < t)
        rw [compensatedGaussian_zero]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right hr ht.le))))
      · right
        intro t (ht : 0 < t)
        rw [compensatedGaussian_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right hr ht.le))))
    · left
      intro t (ht : 0 < t)
      rw [compensatedGaussian_of_pos h]
      positivity
  by_cases hi : IntegrableOn (compensatedGaussian s r) (Ioi 0)
  · apply (abs_integral_eq_integral_abs_iff hi).mpr
    exact hsign.imp (ae_restrict_of_forall_mem measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi)
  · have hm : Measurable (compensatedGaussian s r) := by
      unfold compensatedGaussian gaussianOffset
      split_ifs <;> fun_prop
    rw [integral_undef hi, abs_zero]
    exact (integral_undef (mt (integrable_norm_iff hm.aestronglyMeasurable).mp hi)).symm

variable [NormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {s : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- For `-2 < s`, integrability of the kernel-weighted test implies joint integrability
of the compensated Gaussian acting on the test. For nonnegative exponents, the test must
vanish at the pole if the measure charges it. -/
theorem integrable_compensatedGaussian_smul (hs : -2 < s) (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal • f x) μ) :
    Integrable (Function.uncurry fun x t ↦ compensatedGaussian s ‖x‖ t • f x)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hd : Measurable (Function.uncurry fun (x : E) t ↦ compensatedGaussian s ‖x‖ t) := by
    unfold compensatedGaussian gaussianOffset
    split_ifs <;> fun_prop
  refine hd.aestronglyMeasurable.integrable_uncurry_smul_of_integrable_integral_smul ?_ ?_ ?_
  · filter_upwards [eventually_imp_distrib_left.mpr hμ] with x h hz
    exact integrableOn_compensatedGaussian hs (fun h' ↦ norm_ne_zero_iff.mpr (h h' hz))
  · exact .of_forall fun x _ ↦ abs_integral_compensatedGaussian s ‖x‖
  · simp_rw [integral_compensatedGaussian hs, mul_smul]
    exact hg.smul (gaussianConstant s)

-- For positive exponents the pole condition handles the only zero of the real kernel.
omit [OpensMeasurableSpace E] in
private theorem exists_sigmaFinite_support (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal • f x) μ)
    (hi : s ≤ 0 → Integrable f μ) :
    ∃ A : Set E, SigmaFinite (μ.restrict A) ∧ ∀ᵐ x ∂μ, x ∉ A → f x = 0 := by
  rcases le_or_gt s 0 with h | h
  · obtain ⟨A, hA, hf, hσ⟩ := (hi h).aefinStronglyMeasurable.exists_set_sigmaFinite
    exact ⟨A, hσ, (ae_restrict_iff' hA.compl).mp hf⟩
  obtain ⟨A, hA, hf, hσ⟩ := hg.aefinStronglyMeasurable.exists_set_sigmaFinite
  refine ⟨A, hσ, ?_⟩
  filter_upwards [hμ h.le, (ae_restrict_iff' hA.compl).mp hf] with x hx hfx hxA
  by_contra hn
  have hp : 0 < (gasKernel s x).toReal := by
    rw [toReal_gasKernel_of_ne_zero h.ne']
    exact div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx hn)) _) h
  exact smul_ne_zero hp.ne' hn (hfx hxA)

/-- For `-2 < s`, the normalized kernel pairing is a weighted integral of Gaussian pairings
with the compensation term retained. Only nonpositive exponents need an integrable test. For
nonnegative exponents, the test must vanish at the pole if the spatial measure charges it. -/
theorem gaussianConstant_smul_integral_gasKernel_smul_eq_integral_sub_gaussianOffset (hs : -2 < s)
    (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal • f x) μ)
    (hi : s ≤ 0 → Integrable f μ) :
    gaussianConstant s • ∫ x, (gasKernel s x).toReal • f x ∂μ =
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) •
        ((∫ x, exp (-(π * ‖x‖ ^ 2 * t)) • f x ∂μ) -
          gaussianOffset s t • ∫ x, f x ∂μ) := by
  calc
    _ = ∫ x, (∫ t in Ioi (0 : ℝ), compensatedGaussian s ‖x‖ t) • f x ∂μ := by
      simp_rw [integral_compensatedGaussian hs, mul_smul, integral_smul]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, compensatedGaussian s ‖x‖ t • f x ∂μ := by
      obtain ⟨A, hσ, hf⟩ := exists_sigmaFinite_support hμ hg hi
      have hA (g : E → ℝ) : ∫ x in A, g x • f x ∂μ = ∫ x, g x • f x ∂μ :=
        setIntegral_eq_integral_of_ae_compl_eq_zero <| hf.mono fun x hx hxA ↦ by
          rw [hx hxA, smul_zero]
      have h := Integrable.integral_smul_eq_integral_integral_smul
        (K := fun x t ↦ compensatedGaussian s ‖x‖ t) (f := f) (μ := μ.restrict A)
        (integrable_compensatedGaussian_smul hs (fun h ↦ ae_restrict_of_ae (hμ h)) hg.restrict)
      simpa only [hA] using h
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp_rw [compensatedGaussian_apply, mul_smul]
      rw [integral_smul]
      rcases lt_or_ge 0 s with h | h
      · simp only [gaussianOffset_of_pos h, sub_zero, zero_smul, sub_zero]
      · simp_rw [sub_smul]
        have hexp : Integrable (fun x ↦ exp (-(π * ‖x‖ ^ 2 * t)) • f x) μ :=
          (hi h).mono (by fun_prop) (.of_forall fun x ↦ by
            rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
            exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg (mul_nonneg pi_pos.le (sq_nonneg _)) ht.le))))
        rw [integral_sub (g := fun x ↦ gaussianOffset s t • f x) hexp
          ((hi h).smul (gaussianOffset s t)), integral_smul]

/-- For `-2 < s`, the normalized kernel pairing is a weighted integral of Gaussian pairings.
Only nonpositive exponents need an integrable test of mean zero. For nonnegative
exponents, the test must vanish at the pole if the spatial measure charges it. -/
theorem gaussianConstant_smul_integral_gasKernel_smul (hs : -2 < s)
    (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal • f x) μ)
    (hi : s ≤ 0 → Integrable f μ) (h0 : s ≤ 0 → ∫ x, f x ∂μ = 0) :
    gaussianConstant s • ∫ x, (gasKernel s x).toReal • f x ∂μ =
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) • ∫ x, exp (-(π * ‖x‖ ^ 2 * t)) • f x ∂μ := by
  rw [gaussianConstant_smul_integral_gasKernel_smul_eq_integral_sub_gaussianOffset hs hμ hg hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  by_cases h : s ≤ 0
  · rw [h0 h, smul_zero, sub_zero]
  · rw [gaussianOffset_of_pos (lt_of_not_ge h), zero_smul, sub_zero]

end TauCeti.RieszGasKernel
