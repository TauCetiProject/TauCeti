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

/-- Absolute integrability in scale. Only nonnegative exponents require nonzero radius. -/
theorem integrableOn_density {s r : ℝ} (hs : -2 < s) (hr : 0 ≤ s → r ≠ 0) :
    IntegrableOn (density s r) (Ioi 0) := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rcases eq_or_ne r 0 with rfl | hr0
    · have hz : density s 0 = 0 := by
        funext t
        simp [density_of_neg h]
      rw [hz]
      exact integrableOn_zero
    rw [density_neg h]
    exact (integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)).neg
  · have hr0 := hr le_rfl
    rw [funext (density_zero r)]
    exact integrableOn_inv_mul_exp_neg_mul_sub (by positivity) pi_pos
  · have hr0 := hr h.le
    rw [funext (density_of_pos h r)]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)

variable {E : Type*} [NormedAddGroup E]

/-- Mellin representation of all three kernels with the same positive normalization. -/
theorem integral_density {s : ℝ} (hs : -2 < s) {x : E} (hx : 0 ≤ s → x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), density s ‖x‖ t = mass s * (gasKernel s x).toReal := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have h : s < 0 := lt_of_not_ge fun hs ↦ hx hs rfl
    simp [density_of_neg h, gasKernel_of_neg h, Real.zero_rpow (neg_ne_zero.mpr h.ne)]
  have hr := norm_pos_iff.mpr hx0
  rw [mass_def]
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [density_neg h, integral_neg, integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)]
    rw [gasKernel_of_neg h, EReal.toReal_coe, mul_rpow pi_pos.le (by positivity),
      Real.sq_rpow_div_two hr.le (-s), show 1 - -s / 2 / 1 = s / 2 + 1 by ring, neg_div]
    field_simp
  · rw [funext (density_zero ‖x‖), integral_Ioi_inv_mul_exp_neg_mul_sub (by positivity) pi_pos,
      gasKernel_zero_apply_of_ne_zero hx0, EReal.toReal_coe, log_div pi_pos.ne' (by positivity),
      log_mul pi_pos.ne' (by positivity), log_pow]
    norm_num
  · rw [funext (density_of_pos h ‖x‖), integral_rpow_mul_exp_neg_pi_mul_Ioi h hr.le,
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

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {f : E → ℝ} {s : ℝ}

/-- The compensated density times a measurable test is integrable over space and positive
scales if the kernel times the test is integrable. For nonnegative exponents the spatial
measure must give no mass to the pole. -/
theorem integrable_density_mul (hs : -2 < s) (hμ : 0 ≤ s → ∀ᵐ x ∂μ, x ≠ 0)
    (hf : AEStronglyMeasurable f μ)
    (hg : Integrable (fun x ↦ (gasKernel s x).toReal * f x) μ) :
    Integrable (Function.uncurry fun x t ↦ density s ‖x‖ t * f x)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : Measurable (Function.uncurry fun (x : E) t ↦ density s ‖x‖ t) := by
    unfold density offset
    split_ifs <;> fun_prop
  refine (integrable_prod_iff ?_).mpr ?_
  · exact hmeas.aestronglyMeasurable.mul hf.comp_fst
  constructor
  · filter_upwards [eventually_imp_distrib_left.mpr hμ] with x hx
    exact (integrableOn_density hs (fun h ↦ norm_ne_zero_iff.mpr (hx h))).mul_const (f x)
  · refine (hg.norm.const_mul (mass s)).congr ?_
    filter_upwards [eventually_imp_distrib_left.mpr hμ] with x hx
    simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs]
    rw [integral_mul_const, ← abs_integral_density hs (fun h ↦ norm_ne_zero_iff.mpr (hx h)),
      integral_density hs hx, abs_mul, abs_of_pos (mass_pos hs), mul_assoc]

/-- The kernel pairing multiplied by `mass s` is a weighted integral of Gaussian pairings.
Only nonpositive exponents need an integrable test of mean zero. For negative exponents
the spatial measure may have an atom at the origin. -/
theorem integral_mul_of_mean_zero [SFinite μ] (hs : -2 < s) (hμ : 0 ≤ s → ∀ᵐ x ∂μ, x ≠ 0)
    (hf : AEStronglyMeasurable f μ) (hg : Integrable (fun x ↦ (gasKernel s x).toReal * f x) μ)
    (hi : s ≤ 0 → Integrable f μ)
    (h0 : s ≤ 0 → ∫ x, f x ∂μ = 0) :
    mass s * ∫ x, (gasKernel s x).toReal * f x ∂μ =
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * ∫ x, exp (-(π * ‖x‖ ^ 2 * t)) * f x ∂μ := by
  calc
    _ = ∫ x, (∫ t in Ioi (0 : ℝ), density s ‖x‖ t * f x) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [eventually_imp_distrib_left.mpr hμ] with x hx
      rw [integral_mul_const, integral_density hs hx, mul_assoc]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, density s ‖x‖ t * f x ∂μ :=
      integral_integral_swap (integrable_density_mul hs hμ hf hg)
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp_rw [density_apply, mul_assoc (t ^ (s / 2 - 1)) _ (f _)]
      rw [integral_const_mul]
      rcases lt_or_ge 0 s with h | h
      · simp only [offset_of_pos h, sub_zero]
      · rw [integral_sub_const_mul_of_integral_eq_zero (hi h) (h0 h)
          (fun x ↦ exp (-(π * ‖x‖ ^ 2 * t))) (offset s t)]

end TauCeti.GasScale
