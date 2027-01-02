/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.StationaryProcess.Periodogram
import TauCeti.Probability.StationaryProcess.Atoms

/-!
# Off-frequency bounds for the random-phase cosine

For the random-phase cosine of frequency `ν`, let `A_T` be the average over `[0, T]` after
modulation by `exp (-2πiξt)`. Away from the spectral lines `±ν`, the averages tend to zero.
In fact `T • A_T` stays bounded, so the decay is at least as fast as `1/T`. We characterize
the frequencies with this property, including the case of coincident lines at `ν = 0`.

At `ν = 3/2` and `ξ = 1/2` the two contributions to `‖T • A_T‖²` oscillate at frequencies
in the ratio `1 : 2`. They reach their maxima at different times. Their sum is
`(1 - cos(πT)⁴)/(2π²)`, with maximum `1/(2π²)` attained at `T = 1/2`.
-/

public section

noncomputable section

open Complex Filter Real

namespace TauCeti.Examples

/-- For modulation away from both spectral lines, the line at distance `d` contributes
`sin(πTd)²/(2π²d²)` to the squared norm of the modulated integral. -/
theorem norm_intervalIntegral_exp_smul_randomPhaseCosine_sq {ν ξ : ℝ} (h : ξ ≠ ν)
    (h' : ξ ≠ -ν) (T : ℝ) :
    ‖∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • randomPhaseCosine ν t‖ ^ 2 =
      (Real.sin (π * T * (ν - ξ)) ^ 2 / (ν - ξ) ^ 2 +
        Real.sin (π * T * (-ν - ξ)) ^ 2 / (-ν - ξ) ^ 2) / (2 * π ^ 2) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hp := periodogram_randomPhaseCosine ν T ξ
  rw [periodogram_def, div_eq_iff hT] at hp
  have h₁ := sub_ne_zero.mpr h.symm
  have h₂ := sub_ne_zero.mpr h'.symm
  rw [hp]
  simp only [HigherPoleTauberian.squaredSinc_def,
    Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero pi_ne_zero hT) h₁),
    Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero pi_ne_zero hT) h₂)]
  field_simp

/-- A uniform bound for the modulated integral in terms of the distances to the spectral lines. -/
theorem norm_intervalIntegral_exp_smul_randomPhaseCosine_sq_le {ν ξ : ℝ} (h : ξ ≠ ν)
    (h' : ξ ≠ -ν) (T : ℝ) :
    ‖∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • randomPhaseCosine ν t‖ ^ 2 ≤
      (1 / (ν - ξ) ^ 2 + 1 / (-ν - ξ) ^ 2) / (2 * π ^ 2) := by
  rw [norm_intervalIntegral_exp_smul_randomPhaseCosine_sq h h']
  gcongr <;> exact Real.sin_sq_le_one _

/-- The modulated integral of the random-phase cosine stays bounded as the window varies
exactly when the modulation frequency misses both spectral lines. -/
@[simp] theorem isBounded_range_intervalIntegral_exp_smul_randomPhaseCosine_iff (ν ξ : ℝ) :
    Bornology.IsBounded (Set.range fun T : ℝ ↦
      ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • randomPhaseCosine ν t) ↔
      ξ ≠ ν ∧ ξ ≠ -ν := by
  simp only [isBounded_iff_forall_norm_le, Set.forall_mem_range]
  constructor
  · intro hb
    have hz := (isInnerStationary_randomPhaseCosine ν).tendsto_average_exp_smul_zero_iff
      (continuous_randomPhaseCosine ν).continuousAt ξ
    have hm := hz.mp (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
      (ε := fun T : ℝ ↦ T⁻¹) tendsto_inv_atTop_zero (isBoundedUnder_of hb))
    simpa [ne_comm] using hm
  · rintro ⟨h, h'⟩
    exact ⟨_, fun T ↦ Real.le_sqrt_of_sq_le
      (norm_intervalIntegral_exp_smul_randomPhaseCosine_sq_le h h' T)⟩

-- At frequency 1/2 for the cosine of frequency 3/2, the exact maximum of ‖T • A_T‖².
example :
    IsGreatest (Set.range fun T : ℝ ↦
      ‖T • T⁻¹ • ∫ t in (0 : ℝ)..T,
        cexp (-(2 * π * (1 / 2 : ℝ) * t * I)) • randomPhaseCosine (3 / 2) t‖ ^ 2)
      (1 / (2 * π ^ 2)) := by
  have h (T : ℝ) :
      ‖T • T⁻¹ • ∫ t in (0 : ℝ)..T,
        cexp (-(2 * π * (1 / 2 : ℝ) * t * I)) • randomPhaseCosine (3 / 2) t‖ ^ 2 =
        (1 - Real.cos (π * T) ^ 4) / (2 * π ^ 2) := by
    rcases eq_or_ne T 0 with rfl | hT
    · simp
    rw [smul_inv_smul₀ hT, norm_intervalIntegral_exp_smul_randomPhaseCosine_sq
      (by norm_num) (by norm_num)]
    norm_num
    rw [mul_comm (π * T) 2, Real.sin_two_mul]
    simp only [mul_pow, Real.sin_sq]
    ring
  rw [funext h]
  constructor
  · refine ⟨1 / 2, ?_⟩
    simp only [← div_eq_mul_one_div, Real.cos_pi_div_two, zero_pow (by decide : 4 ≠ 0), sub_zero]
  · rintro _ ⟨T, rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

end TauCeti.Examples
