/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.Analysis.SpecialFunctions.Integrals.FrullaniExp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero

/-!
# Gaussian representation of the Riesz gas kernel

For `-2 < s` and `x ≠ 0` the gas kernel is a scale integral of compensated Gaussians.
When `-2 < s < 0` the formula also holds at the origin, where both sides vanish.
For positive exponents the Gamma integral suffices. At zero we subtract a
reference Gaussian to obtain the logarithm. For `-2 < s < 0` we subtract
one to make the integrand integrable at small scales. Both corrections vanish
against mean-zero tests, giving the same paired formula in all three cases.

The test may take values in a real normed space, including the complex numbers. For joint
integrability it suffices that the kernel-weighted test is integrable, with the test vanishing
at any atom at the pole for nonnegative exponents. No separate measurability of the test is
required. In an incomplete target space both Bochner integrals in the pairing are zero.
-/

public section
noncomputable section
open MeasureTheory Real Set Filter

namespace TauCeti.GasScale

/-- Mass factor in the Mellin transform of the spatial Gaussian, positive for `-2 < s`. -/
def mass (s : ℝ) := π ^ (-(s / 2)) * 2 * Gamma (s / 2 + 1)

/-- Formula for the mass in the Gaussian representation. -/
theorem mass_def (s : ℝ) : mass s = π ^ (-(s / 2)) * 2 * Gamma (s / 2 + 1) := (rfl)

/-- The mass at the logarithmic exponent. -/
@[simp] theorem mass_zero : mass 0 = 2 := by simp [mass_def]

/-- The Mellin factor is strictly positive above the lower threshold. -/
theorem mass_pos {s : ℝ} (hs : -2 < s) : 0 < mass s :=
  mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))

/-- Subtract the constant at zero for negative powers and a fixed reference Gaussian
for the logarithm. Neither subtraction affects a pairing against a mean-zero test. -/
def offset (s t : ℝ) : ℝ :=
  if s < 0 then 1 else if s = 0 then exp (-(π * t)) else 0

/-- Formula for the correction at an arbitrary exponent. -/
theorem offset_def (s t : ℝ) :
    offset s t = (if s < 0 then 1 else if s = 0 then exp (-(π * t)) else 0) := (rfl)

/-- The Gaussian integrand after compensation at the lower endpoint. -/
def density (s r t : ℝ) : ℝ :=
  t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - offset s t)

/-- Negative exponents require subtraction of the constant at zero. -/
@[simp] theorem offset_of_neg {s : ℝ} (hs : s < 0) (t : ℝ) : offset s t = 1 := by
  simp [offset, hs]

/-- The logarithmic reference scale is the unit radius. -/
@[simp] theorem offset_zero (t : ℝ) : offset 0 t = exp (-(π * t)) := by
  simp [offset]

/-- Positive exponents require no correction. -/
@[simp] theorem offset_of_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : offset s t = 0 := by
  simp [offset, hs.not_gt, hs.ne']

/-- The scale weight times the difference from the reference value. -/
theorem density_apply (s r t : ℝ) :
    density s r t = t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - offset s t) := (rfl)

/-- The compensated power integrand for a negative exponent. -/
@[simp] theorem density_of_neg {s : ℝ} (hs : s < 0) (r t : ℝ) :
    density s r t = t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - 1) := by
  rw [density_apply, offset_of_neg hs]

/-- Frullani integrand for the logarithmic kernel. -/
@[simp] theorem density_zero (r t : ℝ) :
    density 0 r t = t⁻¹ * (exp (-(π * r ^ 2 * t)) - exp (-(π * t))) := by
  simp [density_apply, rpow_neg_one]

/-- The ordinary Gaussian integrand for a positive exponent. -/
@[simp] theorem density_of_pos {s : ℝ} (hs : 0 < s) (r t : ℝ) :
    density s r t = t ^ (s / 2 - 1) * exp (-(π * r ^ 2 * t)) := by
  rw [density_apply, offset_of_pos hs, sub_zero]

private theorem density_neg {s : ℝ} (hs : s < 0) (r : ℝ) :
    density s r = fun t ↦ -(t ^ (-(-s / 2 + 1)) *
      (1 - exp (-((π * r ^ 2 * t) ^ (1 : ℝ))))) := by
  funext t
  rw [density_of_neg hs, rpow_one, show s / 2 - 1 = -(-s / 2 + 1) by ring]
  ring

/-- Absolute integrability in scale. For `-2 < s`, only nonnegative exponents require
a nonzero radius. -/
theorem integrableOn_density {s r : ℝ} (hs : -2 < s) (hr : 0 ≤ s → r ≠ 0) :
    IntegrableOn (density s r) (Ioi 0) := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [density_neg h]
    exact (integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)).neg
  · have hr0 := hr le_rfl
    rw [funext (density_zero r)]
    exact integrableOn_inv_mul_exp_neg_mul_sub (by positivity) pi_pos
  · have hr0 := hr h.le
    rw [funext (density_of_pos h r)]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)

variable {E : Type*} [NormedAddGroup E]

/-- For `-2 < s`, all three kernels have the same Mellin normalization.
At the origin this identity applies only when `s < 0`. -/
theorem integral_density {s : ℝ} (hs : -2 < s) {x : E} (hx : 0 ≤ s → x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), density s ‖x‖ t = mass s * (gasKernel s x).toReal := by
  rw [mass_def]
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [density_neg h, integral_neg, integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)]
    rw [gasKernel_of_neg h, EReal.toReal_coe, mul_rpow pi_pos.le (by positivity),
      Real.sq_rpow_div_two (norm_nonneg x) (-s),
      show 1 - -s / 2 / 1 = s / 2 + 1 by ring, neg_div]
    field_simp
  · have hx0 := hx le_rfl
    rw [funext (density_zero ‖x‖), integral_Ioi_inv_mul_exp_neg_mul_sub (by positivity) pi_pos,
      gasKernel_zero_apply_of_ne_zero hx0, EReal.toReal_coe, log_div pi_pos.ne' (by positivity),
      log_mul pi_pos.ne' (by positivity), log_pow]
    norm_num
  · have hx0 := hx h.le
    rw [funext (density_of_pos h ‖x‖), integral_rpow_mul_exp_neg_pi_mul_Ioi h (norm_nonneg x),
      gasKernel_of_ne_zero h.ne' hx0, EReal.toReal_coe,
      Gamma_add_one (show s / 2 ≠ 0 by positivity)]
    field_simp

/-- At fixed radius the compensated density has constant sign in scale, so that
the absolute integral is the absolute value of the signed integral. -/
theorem abs_integral_density {s r : ℝ} (hs : -2 < s) (hr : 0 ≤ s → r ≠ 0) :
    |∫ t in Ioi (0 : ℝ), density s r t| = ∫ t in Ioi (0 : ℝ), |density s r t| := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · apply (abs_integral_eq_integral_abs_iff (integrableOn_density hs hr)).mpr
    right
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    rw [density_of_neg h, Pi.zero_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  · have hr0 := hr le_rfl
    simp_rw [density_zero]
    rw [integral_Ioi_abs_inv_mul_exp_neg_mul_sub (by positivity) pi_pos,
      integral_Ioi_inv_mul_exp_neg_mul_sub (by positivity) pi_pos]
  · apply (abs_integral_eq_integral_abs_iff (integrableOn_density hs hr)).mpr
    left
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht
    rw [density_of_pos h, Pi.zero_apply]
    positivity

-- At an admissible zero of the kernel, the compensation cancels the Gaussian at every scale.
private theorem density_eq_zero_of_gasKernel_toReal_eq_zero {s : ℝ} {x : E} (hx : 0 ≤ s → x ≠ 0)
    (h : (gasKernel s x).toReal = 0) (t : ℝ) : density s ‖x‖ t = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have hn : s < 0 := lt_of_not_ge fun hs ↦ hx hs rfl
    simp [density_of_neg hn]
  rcases eq_or_ne s 0 with rfl | hs
  · rw [gasKernel_zero_apply_of_ne_zero hx0, EReal.toReal_coe, neg_eq_zero] at h
    simp [eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr hx0) h]
  · rw [gasKernel_of_ne_zero hs hx0, EReal.toReal_coe] at h
    exact (div_ne_zero (rpow_pos_of_pos (norm_pos_iff.mpr hx0) _).ne' hs h).elim

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {s : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

-- Divide the weighted test by the signed scale integral, which is measurable by construction.
-- Where the integral vanishes, the density times the test vanishes as well.
private theorem aestronglyMeasurable_density_smul (hs : -2 < s)
    (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : AEStronglyMeasurable (fun x ↦ (gasKernel s x).toReal • f x) μ) :
    AEStronglyMeasurable (Function.uncurry fun x t ↦ density s ‖x‖ t • f x)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hd : Measurable (Function.uncurry fun (x : E) t ↦ density s ‖x‖ t) := by
    unfold density offset
    split_ifs <;> fun_prop
  have hk : Measurable (fun x : E ↦ ∫ t in Ioi (0 : ℝ), density s ‖x‖ t) :=
    hd.stronglyMeasurable.integral_prod_right'.measurable
  have hf := hk.inv.aestronglyMeasurable.smul (hg.fun_const_smul (mass s))
  refine (hd.aestronglyMeasurable.smul hf.comp_fst).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (eventually_imp_distrib_left.mpr hμ)] with ⟨x, t⟩ hp
  simp only [Pi.smul_apply', Pi.inv_apply, Function.uncurry_apply_pair]
  by_cases hz : f x = 0
  · simp [hz]
  have hx : 0 ≤ s → x ≠ 0 := fun h ↦ hp h hz
  by_cases h : (gasKernel s x).toReal = 0
  · simp [density_eq_zero_of_gasKernel_toReal_eq_zero hx h]
  rw [integral_density hs hx, smul_smul (mass s),
    inv_smul_smul₀ (mul_ne_zero (mass_pos hs).ne' h)]

/-- For `-2 < s`, integrability of the kernel-weighted test implies joint integrability
of the compensated density acting on the test. For nonnegative exponents, the test must
vanish at the pole if the measure charges it. -/
theorem integrable_density_smul (hs : -2 < s) (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal • f x) μ) :
    Integrable (Function.uncurry fun x t ↦ density s ‖x‖ t • f x)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine (integrable_prod_iff
    (aestronglyMeasurable_density_smul hs hμ hg.aestronglyMeasurable)).mpr ⟨?_, ?_⟩
  · filter_upwards [eventually_imp_distrib_left.mpr hμ] with x hx
    by_cases hz : f x = 0
    · simp [hz]
    exact (integrableOn_density hs (fun h ↦ norm_ne_zero_iff.mpr (hx h hz))).smul_const (f x)
  · refine (hg.norm.const_mul (mass s)).congr ?_
    filter_upwards [eventually_imp_distrib_left.mpr hμ] with x hx
    by_cases hz : f x = 0
    · simp [hz]
    have hn : 0 ≤ s → x ≠ 0 := fun h ↦ hx h hz
    simp only [Function.uncurry_apply_pair, norm_smul, Real.norm_eq_abs]
    rw [integral_mul_const, ← abs_integral_density hs (fun h ↦ norm_ne_zero_iff.mpr (hn h)),
      integral_density hs hn, abs_mul, abs_of_pos (mass_pos hs), mul_assoc]

/-- For `-2 < s`, the kernel pairing multiplied by `mass s` is a weighted integral of Gaussian
pairings. Only nonpositive exponents need an integrable test of mean zero. For nonnegative
exponents, the test must vanish at the pole if the spatial measure charges it. -/
theorem integral_smul_of_mean_zero [SFinite μ] (hs : -2 < s)
    (hμ : 0 ≤ s → ∀ᵐ x ∂μ, f x ≠ 0 → x ≠ 0)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal • f x) μ)
    (hi : s ≤ 0 → Integrable f μ) (h0 : s ≤ 0 → ∫ x, f x ∂μ = 0) :
    mass s • ∫ x, (gasKernel s x).toReal • f x ∂μ =
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) • ∫ x, exp (-(π * ‖x‖ ^ 2 * t)) • f x ∂μ := by
  by_cases hF : CompleteSpace F
  case neg => simp [integral_of_not_completeSpace hF]
  calc
    _ = ∫ x, (∫ t in Ioi (0 : ℝ), density s ‖x‖ t • f x) ∂μ := by
      rw [← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [eventually_imp_distrib_left.mpr hμ] with x hx
      by_cases hz : f x = 0
      · simp [hz]
      rw [integral_smul_const, integral_density hs (fun h ↦ hx h hz), smul_smul]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, density s ‖x‖ t • f x ∂μ :=
      integral_integral_swap (integrable_density_smul hs hμ hg)
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp_rw [density_apply, mul_smul]
      rw [integral_smul]
      rcases lt_or_ge 0 s with h | h
      · simp only [offset_of_pos h, sub_zero]
      · simp_rw [sub_smul]
        rw [integral_sub_eq_left_of_integral_eq_zero _ (g := fun x ↦ offset s t • f x)
          ((hi h).smul (offset s t))
          (by simp only [integral_smul, h0 h, smul_zero])]

end TauCeti.GasScale
