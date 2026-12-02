/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Transform
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Scattering data of a Dirac subinterval

The scattering functions of the translated potential on a subinterval can be read from the
full-interval data at its endpoints. The inverse of the scattering matrix at the left endpoint
has an explicit form because its determinant is one. The finite-time Plancherel identity on the
subinterval reads `∫ log |a_{s→t}(x)| dx = (π/2) ∫_s^t |q|²`
(`TauCeti.integral_log_norm_diracScatteringA_comp_add`,
`TauCeti.integral_log_norm_diracScatteringA_indicator_Ioo`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. 199 (2024), 741–793, Section 9.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate Interval ENNReal

namespace TauCeti

variable {q : ℝ → ℂ} {s t : ℝ}

/-- Recover the transmission coefficient on the subinterval from the scattering coefficients
at the two endpoints. -/
theorem diracScatteringA_comp_add_eq_sub (hq : IntegrableOn q (Icc 0 t)) (hs : s ∈ Icc 0 t)
    (z : ℂ) :
    diracScatteringA (fun u ↦ q (s + u)) (t - s) z =
      diracScatteringA q t z * conj (diracScatteringA q s (conj z)) -
        diracScatteringB q t z * conj (diracScatteringB q s (conj z)) := by
  have hdet := diracScatteringA_mul_conj_sub_diracScatteringB_mul_conj
    (hq.mono_set (Icc_subset_Icc_right hs.2)) hs.1 z
  linear_combination
    -conj (diracScatteringA q s (conj z)) * diracScatteringA_eq_add hq hs z +
    conj (diracScatteringB q s (conj z)) * diracScatteringB_eq_add hq hs z -
    diracScatteringA (fun u ↦ q (s + u)) (t - s) z * hdet

/-- Recover the reflected coefficient on the subinterval, with the phase for its placement on
the original time axis, from the scattering coefficients at the two endpoints. -/
theorem mul_diracScatteringB_comp_add_eq_sub (hq : IntegrableOn q (Icc 0 t)) (hs : s ∈ Icc 0 t)
    (z : ℂ) :
    exp (2 * I * (s * z)) * diracScatteringB (fun u ↦ q (s + u)) (t - s) z =
      diracScatteringB q t z * diracScatteringA q s z -
        diracScatteringA q t z * diracScatteringB q s z := by
  have hdet := diracScatteringA_mul_conj_sub_diracScatteringB_mul_conj
    (hq.mono_set (Icc_subset_Icc_right hs.2)) hs.1 z
  linear_combination
    -diracScatteringA q s z * diracScatteringB_eq_add hq hs z +
    diracScatteringB q s z * diracScatteringA_eq_add hq hs z -
    exp (2 * I * (s * z)) * diracScatteringB (fun u ↦ q (s + u)) (t - s) z * hdet

/-- The transmission coefficient of the subinterval in terms of the Hermite–Biehler functions
at the two endpoints. Reflections in the spectral argument occur at the left endpoint. -/
theorem diracScatteringA_comp_add_eq_hermiteBiehler (hq : IntegrableOn q (Icc 0 t))
    (hs : s ∈ Icc 0 t) (z : ℂ) :
    diracScatteringA (fun u ↦ q (s + u)) (t - s) z =
      exp (I * ((t - s : ℝ) * z)) *
        (diracHermiteBiehler q t z * conj (diracHermiteBiehlerDirichlet q s (conj z)) -
          diracHermiteBiehlerDirichlet q t z * conj (diracHermiteBiehler q s (conj z))) /
        (2 * I) := by
  have hqt : IntegrableOn q (uIcc 0 t) := by simpa [uIcc_of_le (hs.1.trans hs.2)] using hq
  have hqs : IntegrableOn q (uIcc 0 s) := by
    simpa [uIcc_of_le hs.1] using hq.mono_set (Icc_subset_Icc_right hs.2)
  have he : conj (exp (I * (s * conj z))) = exp (-(I * (s * z))) := by
    rw [← exp_conj]
    simp only [map_mul, conj_I, conj_ofReal, conj_conj, neg_mul]
  have hp : exp (I * ((t - s : ℝ) * z)) = exp (I * (t * z)) * exp (-(I * (s * z))) := by
    rw [← exp_add]
    push_cast
    congr 1
    ring
  rw [diracScatteringA_comp_add_eq_sub hq hs, diracScatteringA_eq hqt, diracScatteringB_eq hqt,
    diracScatteringA_eq hqs, diracScatteringB_eq hqs, hp]
  simp only [map_div₀, map_mul, map_add, map_sub, map_ofNat, conj_I, he]
  field_simp [I_ne_zero]
  ring_nf
  simp [pow_two, I_mul_I]
  ring

/-- The reflected coefficient of the subinterval in terms of the Hermite–Biehler functions
at the two endpoints. -/
theorem diracScatteringB_comp_add_eq_hermiteBiehler (hq : IntegrableOn q (Icc 0 t))
    (hs : s ∈ Icc 0 t) (z : ℂ) :
    diracScatteringB (fun u ↦ q (s + u)) (t - s) z =
      exp (I * ((t - s : ℝ) * z)) *
        (diracHermiteBiehlerDirichlet q t z * diracHermiteBiehler q s z -
          diracHermiteBiehler q t z * diracHermiteBiehlerDirichlet q s z) /
        (2 * I) := by
  have hqt : IntegrableOn q (uIcc 0 t) := by simpa [uIcc_of_le (hs.1.trans hs.2)] using hq
  have hqs : IntegrableOn q (uIcc 0 s) := by
    simpa [uIcc_of_le hs.1] using hq.mono_set (Icc_subset_Icc_right hs.2)
  apply (mul_left_cancel₀ (exp_ne_zero (2 * I * (s * z))))
  rw [mul_diracScatteringB_comp_add_eq_sub hq hs, diracScatteringA_eq hqt, diracScatteringB_eq hqt,
    diracScatteringA_eq hqs, diracScatteringB_eq hqs]
  have hp : exp (2 * I * (s * z)) * exp (I * ((t - s : ℝ) * z)) =
      exp (I * (t * z)) * exp (I * (s * z)) := by
    rw [← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  conv_rhs => rw [← mul_div_assoc, ← mul_assoc, hp]
  field_simp [I_ne_zero]
  ring_nf
  simp [pow_two, I_mul_I]

/-- Restricting a potential to `(s,t)` and scattering up to `t` gives the corresponding
subinterval data. The reflected coefficient has the phase for translation back by `s`. -/
theorem diracScatteringA_and_B_indicator_Ioo (hq : IntegrableOn q (Icc s t))
    (hs : 0 ≤ s) (hst : s ≤ t) (z : ℂ) :
    diracScatteringA ((Ioo s t).indicator q) t z =
      diracScatteringA (fun u ↦ q (s + u)) (t - s) z ∧
    diracScatteringB ((Ioo s t).indicator q) t z =
      exp (2 * I * (s * z)) * diracScatteringB (fun u ↦ q (s + u)) (t - s) z := by
  let q₀ : ℝ → ℂ := fun u ↦ q (s + u)
  have hqs := hq.comp_add_right_Icc s
  have hshift : IntegrableOn q₀ (Icc 0 (t - s)) := by
    simpa [q₀, add_comm] using hqs
  have hlength : 0 ≤ t - s := sub_nonneg.mpr hst
  have hlocal :
      diracScatteringMatrix ((Ioo s t).indicator q) t z =
        diracScatteringMatrix ((Ici s).indicator (fun u ↦ q₀ (u - s))) t z := by
    apply diracScatteringMatrix_congr_ae _ z
    filter_upwards [Measure.ae_ne volume s, Measure.ae_ne volume t] with u hus hut hu
    have hut' : u ≤ t := ((uIoc_of_le (hs.trans hst)) ▸ hu).2
    have hq₀ : q₀ (u - s) = q u := by
      unfold q₀
      congr 1
      ring
    by_cases h : s ≤ u
    · have hm : u ∈ Ioo s t := ⟨lt_of_le_of_ne h (Ne.symm hus), lt_of_le_of_ne hut' hut⟩
      rw [indicator_of_mem hm, indicator_of_mem (by simpa only [mem_Ici] using h : u ∈ Ici s), hq₀]
    · rw [indicator_of_notMem (fun hu' : u ∈ Ioo s t ↦ h hu'.1.le),
        indicator_of_notMem (by simpa only [mem_Ici] using h : u ∉ Ici s)]
  have ha := diracScatteringA_indicator_comp_sub hshift hlength hs z
  have hb := diracScatteringB_indicator_comp_sub hshift hlength hs z
  rw [sub_add_cancel] at ha hb
  exact ⟨by simpa only [diracScatteringA_def, hlocal] using ha,
    by simpa only [diracScatteringB_def, hlocal] using hb⟩

/-- The finite reflection ratio of the cut-off potential is the reflection ratio for the
translated subinterval, multiplied by the spectral phase for its left endpoint. -/
theorem diracScatteringB_div_A_indicator_Ioo (hq : IntegrableOn q (Icc s t))
    (hs : 0 ≤ s) (hst : s ≤ t) (z : ℂ) :
    diracScatteringB ((Ioo s t).indicator q) t z / diracScatteringA ((Ioo s t).indicator q) t z =
      exp (2 * I * (s * z)) *
        (diracScatteringB (fun u ↦ q (s + u)) (t - s) z /
          diracScatteringA (fun u ↦ q (s + u)) (t - s) z) := by
  obtain ⟨hA, hB⟩ := diracScatteringA_and_B_indicator_Ioo hq hs hst z
  rw [hA, hB, mul_div_assoc]

/-- A potential square integrable on `[s, t]`, translated by `s`, is square integrable on
`[0, t - s]`. -/
private theorem memLp_comp_add_restrict_Icc (hq : MemLp q 2 (volume.restrict (Icc s t))) :
    MemLp (fun u ↦ q (s + u)) 2 (volume.restrict (Icc 0 (t - s))) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ s + u) (volume.restrict (Icc 0 (t - s)))
      (volume.restrict (Icc s t)) := by
    have h := (measurePreserving_add_left volume s).restrict_preimage
      (measurableSet_Icc : MeasurableSet (Icc s t))
    simpa only [preimage_const_add_Icc, sub_self] using h
  exact hq.comp_measurePreserving hmp

/-- **The Plancherel identity of a subinterval.** For `q` square integrable on `[s, t]`, the
transmission coefficient `a_{s→t}` of the translated potential satisfies
`∫ log |a_{s→t}(x)| dx = (π/2) ∫_s^t |q|²`. -/
theorem integral_log_norm_diracScatteringA_comp_add
    (hq : MemLp q 2 (volume.restrict (Icc s t))) (hst : s ≤ t) :
    ∫ x : ℝ, Real.log ‖diracScatteringA (fun u ↦ q (s + u)) (t - s) x‖ =
      Real.pi / 2 * ∫ r in s..t, ‖q r‖ ^ 2 := by
  rw [integral_log_norm_diracScatteringA (memLp_comp_add_restrict_Icc hq) (sub_nonneg.mpr hst),
    intervalIntegral.integral_comp_add_left (fun r ↦ ‖q r‖ ^ 2) s]
  simp

/-- **The Plancherel identity of a subinterval, cut-off form.** For `0 ≤ s ≤ t` and `q` square
integrable on `[s, t]`, the potential `q 1_{(s, t)}` satisfies
`∫ log |a(t, x)| dx = (π/2) ∫_s^t |q|²`. -/
theorem integral_log_norm_diracScatteringA_indicator_Ioo
    (hq : MemLp q 2 (volume.restrict (Icc s t))) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x : ℝ, Real.log ‖diracScatteringA ((Ioo s t).indicator q) t x‖ =
      Real.pi / 2 * ∫ r in s..t, ‖q r‖ ^ 2 := by
  have hqI : IntegrableOn q (Icc s t) := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp_rw [fun x : ℝ ↦ (diracScatteringA_and_B_indicator_Ioo hqI hs hst (x : ℂ)).1]
  exact integral_log_norm_diracScatteringA_comp_add hq hst

end TauCeti
