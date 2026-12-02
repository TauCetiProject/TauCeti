/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Exp.TailL2

/-!
# An exponential bound for the Dirac reflection tail

For a square-integrable potential on the positive half-line, the difference between
the integrals of `q(s) exp(2 i s z) / a(s,z)^2` at two truncation times is controlled by
the `L²` norm of the full omitted tail. The Riccati integral identity transfers the estimate
to the reflection coefficient.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex MeasureTheory Set
open scoped Interval

namespace TauCeti

/-- In the closed upper half-plane, the phased potential divided by `a(s,z)^2` is interval
integrable on `[0, T]` for a potential integrable there. -/
theorem intervalIntegrable_mul_cexp_div_diracScatteringA_sq {q : ℝ → ℂ} {T : ℝ} {z : ℂ}
    (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) (hz : 0 ≤ z.im) :
    IntervalIntegrable (fun s ↦ q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2)
      volume 0 T := by
  have hw : ContinuousOn (fun s : ℝ ↦ exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2)
      (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (Continuous.continuousOn (by fun_prop)).div
      ((continuousOn_time_diracScatteringA hq hT z).pow 2) fun s hs ↦ pow_ne_zero _
        (diracScatteringA_ne_zero_of_im_nonneg (hq.mono_set (Icc_subset_Icc_right hs.2)) hs.1 hz)
  simpa only [mul_div_assoc] using
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hq).mul_continuousOn hw

/-- The difference between truncations of the integral of `q(s) exp(2 i s z) / a(s,z)^2`
is bounded by the omitted `L²` norm of the potential times `exp(-2 Im z t) / (2 √(Im z))`. -/
theorem norm_integral_sub_integral_div_diracScatteringA_sq_le {q : ℝ → ℂ} {t T : ℝ} {z : ℂ}
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) (htT : t ≤ T) (hz : 0 < z.im) :
    ‖(∫ s in (0 : ℝ)..T, q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2) -
      (∫ s in (0 : ℝ)..t, q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2)‖ ≤
      (Real.exp (-2 * z.im * t) / (2 * Real.sqrt z.im)) * lpNorm q 2 (volume.restrict (Ioi t)) := by
  let g (s : ℝ) := q s * exp (2 * I * (s * z)) / diracScatteringA q s z ^ 2
  have hT := ht.trans htT
  have hqT : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_Icc_of_Ici one_le_two
  have hgi : IntervalIntegrable g volume 0 T :=
    intervalIntegrable_mul_cexp_div_diracScatteringA_sq hqT hT hz.le
  have hgt : IntervalIntegrable g volume 0 t := hgi.mono_set (uIcc_subset_uIcc
    left_mem_uIcc (uIcc_of_le hT ▸ ⟨ht, htT⟩))
  have heq : (∫ s in (0 : ℝ)..T, g s) - (∫ s in (0 : ℝ)..t, g s) = ∫ s in t..T, g s :=
    intervalIntegral.integral_interval_sub_left hgi hgt
  -- Fold the common integrand to subtract the two truncations.
  change ‖(∫ s in (0 : ℝ)..T, g s) - (∫ s in (0 : ℝ)..t, g s)‖ ≤ _
  rw [heq, intervalIntegral.integral_of_le htT]
  have hqt : MemLp q 2 (volume.restrict (Ioi t)) :=
    hq.restrict_of_subset (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))
  have hb := norm_setIntegral_le_exp_div_sqrt_mul_lpNorm_Ioi
    (rate := 2 * z.im) (by positivity) (S := Ioc t T) Ioc_subset_Ioi_self hqt
    (g := g) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact norm_mul_cexp_div_diracScatteringA_sq_le
        (hqT.mono_set (Icc_subset_Icc_right hs.2)) (ht.trans hs.1.le) hz.le)
  have hsqrt : Real.sqrt (2 * (2 * z.im)) = 2 * Real.sqrt z.im := by
    rw [← mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num)]
  simpa only [hsqrt, neg_mul] using hb

/-- Quantitative truncation bound for the Dirac reflection ratio at a point in the upper
half-plane. The error is controlled by the `L²` norm of the potential beyond the earlier time. -/
theorem norm_sub_diracScatteringRho_le {q : ℝ → ℂ} {t T : ℝ} {z : ℂ}
    (hq : MemLp q 2 (volume.restrict (Ici 0))) (ht : 0 ≤ t) (htT : t ≤ T) (hz : 0 < z.im) :
    ‖diracScatteringRho q T z - diracScatteringRho q t z‖ ≤
      (Real.exp (-2 * z.im * t) / (2 * Real.sqrt z.im)) * lpNorm q 2 (volume.restrict (Ioi t)) := by
  have hqT : IntegrableOn q (Icc 0 T) :=
    hq.integrableOn_Icc_of_Ici one_le_two
  rw [diracScatteringRho_eq_integral hqT (ht.trans htT) hz.le,
    diracScatteringRho_eq_integral (hqT.mono_set (Icc_subset_Icc_right htT)) ht hz.le]
  exact norm_integral_sub_integral_div_diracScatteringA_sq_le hq ht htT hz

end TauCeti
