/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Fourier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivative bound for the reciprocal Haar cutoff

The reciprocal of the Fourier transform of the even Haar correlation has derivative
bounded by `2π` on the reference band `[1/2, 1]`. Together with its bound `π²/4`, this
controls the smooth factor used to recover sharp frequency projections from Haar
convolutions. The reciprocal itself is `(π ξ / 2) ^ 2 / sin (π ξ / 2) ^ 4`
(`TauCeti.inv_fourier_shiftCorrelation_haarStep`), and it is continuously differentiable on
the band (`TauCeti.contDiffAt_inv_fourier_shiftCorrelation_haarStep`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public section

noncomputable section

open Set
open scoped FourierTransform

namespace TauCeti

-- Writing the reciprocal as (t / sin² t)² leaves the following factor in its derivative.
private theorem reciprocal_slope_hasDerivAt {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt (fun t ↦ (Real.sin t - 2 * t * Real.cos t) / Real.sin t ^ 3)
      ((2 * t * (1 + 2 * Real.cos t ^ 2) - 4 * Real.sin t * Real.cos t) /
        Real.sin t ^ 4) t := by
  convert ((Real.hasDerivAt_sin t).sub
    (((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_cos t))).div
      ((Real.hasDerivAt_sin t).pow 3) (pow_ne_zero _ ht) using 1
  · rfl
  · dsimp
    field_simp [ht]
    linear_combination (-2 * t) * (Real.sin_sq_add_cos_sq t)

-- This factor increases, so its values at the band endpoints control its absolute value.
private theorem reciprocal_slope_monotoneOn :
    MonotoneOn (fun t ↦ (Real.sin t - 2 * t * Real.cos t) / Real.sin t ^ 3)
      (Icc (Real.pi / 4) (Real.pi / 2)) := by
  have hs {t : ℝ} (ht : t ∈ Icc (Real.pi / 4) (Real.pi / 2)) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
  have hd {t : ℝ} (ht : t ∈ Icc (Real.pi / 4) (Real.pi / 2)) :=
    reciprocal_slope_hasDerivAt (hs ht).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  rw [(hd ht').deriv]
  apply div_nonneg _ (by positivity)
  have hsin := Real.sin_le (x := t) (by linarith [ht'.1, Real.pi_pos])
  have hfactor : 0 ≤ 1 + 2 * Real.cos t ^ 2 := by positivity
  have hquad : 0 ≤ 1 + 2 * Real.cos t ^ 2 - 2 * Real.cos t := by
    nlinarith [sq_nonneg (Real.cos t - 1 / 2)]
  nlinarith [mul_nonneg (hs ht').le hquad,
    mul_nonneg (sub_nonneg.mpr hsin) hfactor]

private theorem abs_reciprocal_slope_le {t : ℝ}
    (ht : t ∈ Icc (Real.pi / 4) (Real.pi / 2)) :
    |(Real.sin t - 2 * t * Real.cos t) / Real.sin t ^ 3| ≤ 4 / Real.pi := by
  have hleft := reciprocal_slope_monotoneOn
    (left_mem_Icc.mpr (by linarith [Real.pi_pos])) ht ht.1
  have hright := reciprocal_slope_monotoneOn ht
    (right_mem_Icc.mpr (by linarith [Real.pi_pos])) ht.2
  have hend : (Real.sin (Real.pi / 4) -
      2 * (Real.pi / 4) * Real.cos (Real.pi / 4)) / Real.sin (Real.pi / 4) ^ 3 =
      2 - Real.pi := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [hsq]
    ring
  dsimp only at hleft hright
  rw [hend] at hleft
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two] at hright
  apply abs_le.mpr
  constructor
  · have hb : -(4 / Real.pi) ≤ 2 - Real.pi := by
      rw [neg_le, le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
    exact hb.trans hleft
  · exact hright.trans ((le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four]))

/-- The reciprocal of the Fourier transform of the even Haar correlation in closed form:
`(π ξ / 2) ^ 2 / sin (π ξ / 2) ^ 4`, with the conventions `0⁻¹ = 0` and `x / 0 = 0` at its
poles. -/
theorem inv_fourier_shiftCorrelation_haarStep (ξ : ℝ) :
    (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹ =
      (((Real.pi * ξ / 2) ^ 2 / Real.sin (Real.pi * ξ / 2) ^ 4 : ℝ) : ℂ) := by
  rw [fourier_shiftCorrelation_haarStep, ← Complex.ofReal_inv]
  congr 1
  by_cases ht : Real.pi * ξ / 2 = 0
  · simp [ht]
  rw [Real.sinc_of_ne_zero ht]
  by_cases hs : Real.sin (Real.pi * ξ / 2) = 0
  · simp [hs]
  field_simp

private theorem reciprocal_hasDerivAt {ξ : ℝ} (hs : Real.sin (Real.pi * ξ / 2) ≠ 0) :
    HasDerivAt
      (fun ξ ↦ (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹)
      ((Real.pi * ((Real.pi * ξ / 2) / Real.sin (Real.pi * ξ / 2) ^ 2) *
        ((Real.sin (Real.pi * ξ / 2) -
          2 * (Real.pi * ξ / 2) * Real.cos (Real.pi * ξ / 2)) /
            Real.sin (Real.pi * ξ / 2) ^ 3) : ℝ) : ℂ) ξ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / Real.sin t ^ 4)
      (2 * ((Real.pi * ξ / 2) / Real.sin (Real.pi * ξ / 2) ^ 2) *
        ((Real.sin (Real.pi * ξ / 2) -
          2 * (Real.pi * ξ / 2) * Real.cos (Real.pi * ξ / 2)) /
            Real.sin (Real.pi * ξ / 2) ^ 3)) (Real.pi * ξ / 2) := by
    convert ((hasDerivAt_id (Real.pi * ξ / 2)).pow 2).div
      ((Real.hasDerivAt_sin _).pow 4) (pow_ne_zero _ hs) using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hcomp := hd.comp ξ (((hasDerivAt_id ξ).const_mul Real.pi).div_const 2)
  have hc := hcomp.ofReal_comp
  simp only [inv_fourier_shiftCorrelation_haarStep]
  convert hc using 1
  · rfl
  · push_cast
    ring

/-- The reciprocal even Haar Fourier cutoff is differentiable at every point of the
closed reference band, including its endpoints. -/
theorem differentiableAt_inv_fourier_shiftCorrelation_haarStep {ξ : ℝ}
    (hξ : ξ ∈ Icc (1 / 2) 1) :
    DifferentiableAt ℝ
      (fun ξ ↦ (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹) ξ := by
  apply (reciprocal_hasDerivAt _).differentiableAt
  exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hξ.1])
    (by nlinarith [Real.pi_pos, hξ.2])).ne'

/-- The reciprocal even Haar Fourier cutoff is continuously differentiable at every point of the
closed reference band. -/
theorem contDiffAt_inv_fourier_shiftCorrelation_haarStep {ξ : ℝ}
    (hξ : ξ ∈ Icc (1 / 2) 1) :
    ContDiffAt ℝ 1
      (fun ξ ↦ (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹) ξ := by
  have hs : Real.sin (Real.pi * ξ / 2) ^ 4 ≠ 0 := pow_ne_zero 4
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hξ.1])
      (by nlinarith [Real.pi_pos, hξ.2])).ne'
  simp_rw [inv_fourier_shiftCorrelation_haarStep]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    (by fun_prop (disch := exact hs) : ContDiffAt ℝ 1
      (fun ξ : ℝ ↦ (Real.pi * ξ / 2) ^ 2 / Real.sin (Real.pi * ξ / 2) ^ 4) ξ)

/-- The first derivative of the reciprocal even Haar Fourier cutoff has modulus at most
`2π` throughout `[1/2, 1]`. -/
theorem norm_deriv_inv_fourier_shiftCorrelation_haarStep_le {ξ : ℝ}
    (hξ : ξ ∈ Icc (1 / 2) 1) :
    ‖deriv
      (fun ξ ↦ (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹) ξ‖ ≤
      2 * Real.pi := by
  let t := Real.pi * ξ / 2
  have ht : t ∈ Icc (Real.pi / 4) (Real.pi / 2) := by
    constructor <;> dsimp [t] <;> nlinarith [Real.pi_pos, hξ.1, hξ.2]
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
  have hnonneg : 0 ≤ t / Real.sin t ^ 2 := div_nonneg
    (by linarith [ht.1, Real.pi_pos]) (sq_nonneg _)
  have hb := norm_inv_fourier_shiftCorrelation_haarStep_le hξ
  rw [inv_fourier_shiftCorrelation_haarStep, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hb
  have hsq : (t / Real.sin t ^ 2) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    convert hb using 1 <;> simp only [t, div_pow] <;> ring
  have hquot : t / Real.sin t ^ 2 ≤ Real.pi / 2 :=
    (sq_le_sq₀ hnonneg Real.pi_div_two_pos.le).mp hsq
  rw [(reciprocal_hasDerivAt hsin.ne').deriv, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hnonneg]
  calc
    _ ≤ Real.pi * (Real.pi / 2) * (4 / Real.pi) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hquot Real.pi_pos.le)
        (abs_reciprocal_slope_le ht) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- The sum of the uniform norms of the reciprocal even Haar Fourier cutoff and its
first derivative on the reference band is less than nine. The two suprema are taken
separately, so the estimate also controls values at different frequencies. -/
theorem sSup_norm_inv_fourier_shiftCorrelation_haarStep_add_sSup_norm_deriv_lt :
    sSup ((fun ξ ↦
      ‖(𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹‖) ''
        Icc (1 / 2 : ℝ) 1) +
      sSup ((fun ξ ↦ ‖deriv
        (fun ξ ↦ (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹) ξ‖) ''
          Icc (1 / 2 : ℝ) 1) < 9 := by
  have hne : (Icc (1 / 2 : ℝ) 1).Nonempty := ⟨1, by norm_num⟩
  have h₀ := csSup_le (hne.image _) (by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact norm_inv_fourier_shiftCorrelation_haarStep_le hξ)
  have h₁ := csSup_le (hne.image _) (by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact norm_deriv_inv_fourier_shiftCorrelation_haarStep_le hξ)
  refine (add_le_add h₀ h₁).trans_lt ?_
  nlinarith [Real.pi_gt_three, Real.pi_lt_d2]

end TauCeti
