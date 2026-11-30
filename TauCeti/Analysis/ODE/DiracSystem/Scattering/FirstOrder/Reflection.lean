/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.MeasureTheory.Integral.Exp.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# First-order approximation of Dirac reflection

On the closed upper half-plane, for a nonnegative cutoff `T` and a potential integrable on
`[0, T]`, the finite reflection differs from its linear exponential integral by at most
`sinh L - L + L * (cosh L - 1)`, with `L` the mass of the potential through the cutoff.
This estimate uses the numerator and transmission bounds from `Scattering/Bound`. For a
potential integrable on `[0, ∞)`, it passes to any pointwise limit of the finite reflections
on the closed upper half-plane, with `L` the half-line mass. On the real axis the half-line
linear integral is a Fourier transform, by `integral_Ioi_mul_exp_eq_fourier_indicator` in
`Analysis/Fourier/HalfLine`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexOrder Interval Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ} {T : ℝ}

/-- For `0 ≤ T`, `q` integrable on `[0, T]` and `0 ≤ Im z`, the finite reflection differs
from the linear integral by at most `sinh L - L + L (cosh L - 1)`, where `L = ∫₀ᵀ ‖q‖` is the
mass through the cutoff. -/
theorem norm_diracScatteringRho_sub_integral_le (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) (hz : 0 ≤ z.im) :
    ‖diracScatteringRho q T z - ∫ s in (0 : ℝ)..T, q s * exp (2 * I * (s * z))‖ ≤
      Real.sinh (∫ s in (0 : ℝ)..T, ‖q s‖) - (∫ s in (0 : ℝ)..T, ‖q s‖) +
        (∫ s in (0 : ℝ)..T, ‖q s‖) * (Real.cosh (∫ s in (0 : ℝ)..T, ‖q s‖) - 1) := by
  let A := diracScatteringA q T z
  let B := diracScatteringB q T z
  let F := ∫ s in (0 : ℝ)..T, q s * exp (2 * I * (s * z))
  let L := ∫ s in (0 : ℝ)..T, ‖q s‖
  have hA : 1 ≤ ‖A‖ := one_le_norm_diracScatteringA hq hT hz
  have hA₀ : A ≠ 0 := diracScatteringA_ne_zero_of_im_nonneg hq hT hz
  have hF : ‖F‖ ≤ L := by
    dsimp only [F, L]
    refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun s hs ↦ ?_) ?_
    · exact norm_mul_exp_mul_I_mul_ofReal_mul_le_norm (q s) zero_le_two hs.1.le hz
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hq.norm
  have hInv : ‖A⁻¹ - 1‖ ≤ ‖A - 1‖ := by
    rw [inv_eq_one_div, div_sub_one hA₀, norm_div, norm_sub_rev]
    exact div_le_self (norm_nonneg _) hA
  rw [diracScatteringRho_def]
  calc
    ‖B / A - F‖ = ‖(B - F) / A + F * (A⁻¹ - 1)‖ := by congr 1; ring
    _ ≤ ‖B - F‖ + ‖F‖ * ‖A⁻¹ - 1‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_mul]
      gcongr
      exact div_le_self (norm_nonneg _) hA
    _ ≤ Real.sinh L - L + L * (Real.cosh L - 1) := by
      exact add_le_add (norm_diracScatteringB_sub_integral_le hq hT hz)
        (mul_le_mul hF (hInv.trans (norm_diracScatteringA_sub_one_le hq hT hz))
          (norm_nonneg _) ((norm_nonneg F).trans hF))

/-- For `q` integrable on `[0, ∞)` and `0 ≤ Im z`, any pointwise infinite limit of the finite
reflections satisfies the same first-order bound with the full half-line mass
`L = ∫_{(0, ∞)} ‖q‖`. -/
theorem norm_sub_diracScattering_firstOrder_le_of_tendsto
    (hq : IntegrableOn q (Ici 0)) (hz : 0 ≤ z.im) {R : ℂ}
    (hR : Tendsto (fun T ↦ diracScatteringRho q T z) atTop (𝓝 R)) :
    ‖R - ∫ s in Ioi (0 : ℝ), q s * exp (2 * I * (s * z))‖ ≤
      Real.sinh (∫ s in Ioi (0 : ℝ), ‖q s‖) - (∫ s in Ioi (0 : ℝ), ‖q s‖) +
        (∫ s in Ioi (0 : ℝ), ‖q s‖) * (Real.cosh (∫ s in Ioi (0 : ℝ), ‖q s‖) - 1) := by
  have hi : IntegrableOn (fun s : ℝ ↦ q s * exp (2 * I * (s * z))) (Ioi 0) := by
    have h := integrable_cexp_neg_mul_smul_of_re_le (s₀ := 0) (s := -(2 * I * z))
      (μ := volume.restrict (Ioi 0)) (by simpa using (hq.mono_set Ioi_subset_Ici_self).integrable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs ↦ (mem_Ioi.1 hs).le) (by simpa using hz)
    refine h.congr (.of_forall fun s ↦ ?_)
    simp only [neg_neg]
    ring_nf
  have hF := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hL := intervalIntegral_tendsto_integral_Ioi 0
    ((hq.mono_set (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)).norm) tendsto_id
  have hC := (Real.continuous_sinh.continuousAt.tendsto.comp hL).sub hL |>.add
    (hL.mul ((Real.continuous_cosh.continuousAt.tendsto.comp hL).sub_const 1))
  refine le_of_tendsto_of_tendsto (hR.sub hF).norm hC ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact norm_diracScatteringRho_sub_integral_le (hq.mono_set Icc_subset_Ici_self) hT hz

end TauCeti
