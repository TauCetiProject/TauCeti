/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integral of a negative power of the norm on a circle

On the circle `ℝ / Tℤ` of length `T > 0` the kernel `(T / ‖b‖) ^ q` is integrable for `q < 1`, with
integral `T * 2 ^ q / (1 - q)` (`AddCircle.lintegral_div_norm_rpow`).
-/

public section

open MeasureTheory Set

namespace AddCircle

/-- For `q < 1` the integral of `(T / ‖b‖) ^ q` over the circle of length `T` is
`T * 2 ^ q / (1 - q)`. -/
theorem lintegral_div_norm_rpow (T : ℝ) [hT : Fact (0 < T)] {q : ℝ} (hq : q < 1) :
    ∫⁻ b : AddCircle T, (ENNReal.ofReal T / ENNReal.ofReal ‖b‖) ^ q =
      ENNReal.ofReal T * ENNReal.ofReal (2 ^ q / (1 - q)) := by
  have hT := hT.out
  have hs : -(Module.finrank ℝ ℝ : ℝ) < -q := by simpa using hq
  have hball : Ioc (-(T / 2)) (-(T / 2) + T) =ᵐ[volume] Metric.ball (0 : ℝ) (T / 2) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, show -(T / 2) + T = T / 2 by ring]
    exact Ioo_ae_eq_Ioc.symm
  have hcongr : ∀ᵐ a : ℝ ∂volume.restrict (Metric.ball (0 : ℝ) (T / 2)),
      (ENNReal.ofReal T / ENNReal.ofReal ‖(a : AddCircle T)‖) ^ q =
        ENNReal.ofReal (T ^ q * ‖a‖ ^ (-q)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with a ha ha0
    have ha' : |a| ≤ |T| / 2 := by
      rw [abs_of_pos hT]; simpa using (mem_ball_zero_iff.1 ha).le
    have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    rw [(AddCircle.norm_coe_eq_abs_iff T hT.ne').2 ha', ← Real.norm_eq_abs,
      ← ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.div_rpow hT.le hpos.le, Real.rpow_neg hpos.le, div_eq_mul_inv]
  have hreal : T ^ q * ∫ a in Metric.ball (0 : ℝ) (T / 2), ‖a‖ ^ (-q) = T * (2 ^ q / (1 - q)) := by
    have h2 : (volume : Measure ℝ).real (Metric.ball 0 1) = 2 := by
      simp [Measure.real, Real.volume_ball]
    have h1 : (T / 2) ^ (1 + -q) = T / 2 * (2 ^ q / T ^ q) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_neg (by positivity),
        Real.div_rpow hT.le zero_le_two, inv_div]
    have : 1 - q ≠ 0 := by linarith
    simp only [TauCeti.integral_norm_rpow_ball hs (half_pos hT).le, h2, Module.finrank_self,
      Nat.cast_one, h1]
    rw [← sub_eq_add_neg]
    field
  rw [← AddCircle.lintegral_preimage T (-(T / 2)), setLIntegral_congr hball,
    lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal
    ((TauCeti.integrableOn_norm_rpow_ball hs).const_mul _) (ae_of_all _ fun a ↦ by positivity),
    integral_const_mul, hreal, ENNReal.ofReal_mul hT.le]

end AddCircle
