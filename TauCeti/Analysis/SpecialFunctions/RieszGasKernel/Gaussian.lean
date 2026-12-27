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
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gaussian representation of the Riesz gas kernel

For positive exponents the Gamma integral suffices. At zero we subtract a
reference Gaussian to obtain the logarithm. For negative exponents we subtract
one to make the integrand integrable at small scales. Both corrections vanish
against mean-zero tests, giving the same paired formula in all three cases.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter

namespace TauCeti.GasScale

/-- The positive mass factor in the Mellin transform of the spatial Gaussian. -/
def mass (s : ℝ) := π ^ (-(s / 2)) * 2 * Gamma (s / 2 + 1)

/-- The Mellin factor is strictly positive above the lower threshold. -/
theorem mass_pos {s : ℝ} (hs : -2 < s) : 0 < mass s :=
  mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))

/-- Subtract the constant at zero for negative powers and a fixed reference Gaussian
for the logarithm. Neither subtraction affects a pairing against a mean-zero test. -/
def offset (s t : ℝ) : ℝ :=
  if s < 0 then 1 else if s = 0 then exp (-(π * t)) else 0

/-- The Gaussian integrand after compensation at the lower endpoint. -/
def density (s r t : ℝ) : ℝ :=
  t ^ (s / 2 - 1) * (exp (-(π * r ^ 2 * t)) - offset s t)

private theorem density_neg {s : ℝ} (hs : s < 0) (r : ℝ) :
    density s r = fun t ↦ -(t ^ (-(-s / 2 + 1)) *
      (1 - exp (-((π * r ^ 2 * t) ^ (1 : ℝ))))) := by
  funext t
  rw [density, offset, ite_eq_left hs, rpow_one, show s / 2 - 1 = -(-s / 2 + 1) by ring]
  ring

private theorem density_zero (r : ℝ) :
    density 0 r = fun t ↦ t⁻¹ * (exp (-(π * r ^ 2 * t)) - exp (-(π * t))) := by
  funext t
  simp [density, offset, rpow_neg_one]

private theorem density_pos {s : ℝ} (hs : 0 < s) (r : ℝ) :
    density s r = fun t ↦ t ^ (s / 2 - 1) * exp (-(π * r ^ 2 * t)) := by
  funext t
  simp [density, offset, hs.not_gt, hs.ne']

/-- The compensated Gaussian is absolutely integrable in scale away from the pole. -/
theorem integrableOn_density {s r : ℝ} (hs : -2 < s) (hr : 0 < r) :
    IntegrableOn (density s r) (Ioi 0) := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [density_neg h]
    exact (integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith)).neg
  · rw [density_zero]
    exact integrableOn_inv_mul_exp_neg_mul_sub (by positivity) pi_pos
  · rw [density_pos h]
    exact integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)

variable {E : Type*} [NormedAddCommGroup E]

/-- Mellin representation of all three kernels with the same positive normalization. -/
theorem integral_density {s : ℝ} (hs : -2 < s) {x : E} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), density s ‖x‖ t = mass s * (gasKernel s x).toReal := by
  have hr := norm_pos_iff.mpr hx
  unfold mass
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [density_neg h, integral_neg, integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (by positivity) (by linarith) (by linarith), gasKernel_of_neg h, EReal.toReal_coe,
      mul_rpow pi_pos.le (by positivity), ← rpow_natCast, ← rpow_mul hr.le]
    rw [show (↑(2 : ℕ) : ℝ) * (-s / 2) = -s by norm_num; ring,
      show 1 - -s / 2 / 1 = s / 2 + 1 by ring, neg_div]
    field_simp
  · rw [density_zero, integral_Ioi_inv_mul_exp_neg_mul_sub (by positivity) pi_pos,
      gasKernel_zero_apply_of_ne_zero hx, EReal.toReal_coe, log_div pi_pos.ne' (by positivity),
      log_mul pi_pos.ne' (by positivity), log_pow]
    norm_num
  · rw [density_pos h, integral_rpow_mul_exp_neg_pi_mul_Ioi h hr.le,
      gasKernel_of_ne_zero h.ne' hx, EReal.toReal_coe,
      Gamma_add_one (show s / 2 ≠ 0 by positivity)]
    field_simp

private theorem abs_integral_density (s r : ℝ) :
    |∫ t in Ioi (0 : ℝ), density s r t| = ∫ t in Ioi (0 : ℝ), |density s r t| := by
  have hsign : (∀ t ∈ Ioi (0 : ℝ), 0 ≤ density s r t) ∨
      (∀ t ∈ Ioi (0 : ℝ), density s r t ≤ 0) := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · right
      intro t (ht : 0 < t)
      rw [density, offset, ite_eq_left h]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))
    · rcases le_total (π * r ^ 2) π with h | h
      · left
        intro t (ht : 0 < t)
        rw [density_zero]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr
          (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h ht.le))))
      · right
        intro t (ht : 0 < t)
        rw [density_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
          (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h ht.le))))
    · left
      intro t (ht : 0 < t)
      rw [density_pos h]
      positivity
  rcases hsign with h | h
  · rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi h)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (abs_of_nonneg (h t ht)).symm
  · rw [abs_of_nonpos (setIntegral_nonpos measurableSet_Ioi h), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (abs_of_nonpos (h t ht)).symm

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {f : E → ℝ} {s : ℝ}

/-- Absolute Fubini via the fixed sign of the density for each spatial point. -/
theorem integrable_density_mul (hs : -2 < s) (hf : Integrable f)
    (hg : Integrable fun x ↦ (gasKernel s x).toReal * f x) :
    Integrable (Function.uncurry fun x t ↦ density s ‖x‖ t * f x)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : Measurable (Function.uncurry fun (x : E) t ↦ density s ‖x‖ t) := by
    unfold density offset
    split_ifs <;> fun_prop
  refine (integrable_prod_iff ?_).mpr ?_
  · exact hmeas.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst
  constructor
  · filter_upwards [Measure.ae_ne volume 0] with x hx
    exact (integrableOn_density hs (norm_pos_iff.mpr hx)).mul_const (f x)
  · refine (hg.norm.const_mul (mass s)).congr ?_
    filter_upwards [Measure.ae_ne volume 0] with x hx
    simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs]
    rw [integral_mul_const, ← abs_integral_density, integral_density hs hx,
      abs_mul, abs_of_pos (mass_pos hs), mul_assoc]

/-- Spatial half of the Gaussian exchange. The only integrability requirements are on
the test and on the kernel times the test. -/
theorem integral_mul_of_mean_zero (hs : -2 < s) (hf : Integrable f)
    (hg : Integrable fun x ↦ (gasKernel s x).toReal * f x) (h0 : ∫ x, f x = 0) :
    mass s * ∫ x, (gasKernel s x).toReal * f x =
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * ∫ x, exp (-(π * ‖x‖ ^ 2 * t)) * f x := by
  calc
    _ = ∫ x, ∫ t in Ioi (0 : ℝ), density s ‖x‖ t * f x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume 0] with x hx
      rw [integral_mul_const, integral_density hs hx, mul_assoc]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, density s ‖x‖ t * f x :=
      integral_integral_swap (integrable_density_mul hs hf hg)
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have h : Integrable fun x ↦ exp (-(π * ‖x‖ ^ 2 * t)) * f x := by
        refine hf.norm.mono' ((Measurable.aestronglyMeasurable
          (by fun_prop : Measurable fun x : E ↦ exp (-(π * ‖x‖ ^ 2 * t)))).mul
          hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      simp_rw [density, mul_assoc (t ^ (s / 2 - 1)) _ (f _), sub_mul]
      rw [integral_const_mul, integral_sub h (hf.const_mul _), integral_const_mul, h0, mul_zero,
        sub_zero]

end TauCeti.GasScale
