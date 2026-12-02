/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Limit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval

/-!
# Infinite-time scattering data of a potential supported on a subinterval

If the potential vanishes almost everywhere after time `T ≥ 0`, then in the closed upper
half-plane the infinite-time reflection ratio `q⌃(z)` is the finite-time ratio
`b(T, z) / a(T, z)` (`TauCeti.diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero`), as
the transmission coefficient is `a(T, z)`
(`TauCeti.diracScatteringALimit_eq_diracScatteringA_of_ae_eq_zero`).

For the cut-off potential `q 1_{(s, t)}`, `0 ≤ s ≤ t`, this gives the scattering data of the
subinterval: the transmission coefficient is `a_{s→t}` and the non-linear Fourier transform is
`(q 1_{(s, t)})⌃(z) = e^{2isz} b_{s→t}(z) / a_{s→t}(z)`, where `a_{s→t}`, `b_{s→t}` are the
scattering functions of the translated potential `q(s + ·)` at time `t - s`
(`TauCeti.diracScatteringALimit_indicator_Ioo`, `TauCeti.diracScatteringRhoLimit_indicator_Ioo`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. 199 (2024), 741–793, Section 9.
-/

public noncomputable section

open Complex MeasureTheory Set Filter

namespace TauCeti

variable {q : ℝ → ℂ} {s t T : ℝ} {z : ℂ}

/-- If the potential vanishes almost everywhere after time `T ≥ 0`, then in the closed upper
half-plane the infinite-time reflection ratio is the reflection ratio at time `T`. -/
theorem diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero
    (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) (hz : 0 ≤ z.im)
    (h0 : ∀ᵐ u ∂volume.restrict (Ioi T), q u = 0) :
    diracScatteringRhoLimit q z = diracScatteringRho q T z := by
  set f : ℝ → ℂ := fun u ↦ q u * exp (2 * I * (u * z)) / diracScatteringA q u z ^ 2 with hf
  have hzero : f =ᵐ[volume.restrict (Ioi T)] 0 := by
    filter_upwards [h0] with u hu
    simp [hf, hu]
  have hIoi : IntegrableOn f (Ioi T) := (integrable_zero _ _ _).congr hzero.symm
  have hcont : ContinuousOn (fun u : ℝ ↦ exp (2 * I * (u * z)) / diracScatteringA q u z ^ 2)
      (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine (Continuous.continuousOn (by fun_prop)).div
      ((continuousOn_time_diracScatteringA hq hT z).pow 2) fun u hu ↦ pow_ne_zero _
        (diracScatteringA_ne_zero_of_im_nonneg (hq.mono_set (Icc_subset_Icc_right hu.2)) hu.1 hz)
  have hIoc : IntervalIntegrable f volume 0 T := by
    have h := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hq).mul_continuousOn hcont
    refine h.congr fun u _ ↦ ?_
    simp only [hf, mul_div_assoc]
  rw [diracScatteringRhoLimit_def, ← intervalIntegral.integral_interval_add_Ioi' hIoc hIoi,
    integral_eq_zero_of_ae hzero, add_zero, diracScatteringRho_eq_integral hq hT hz]

/-- The cut-off potential `q 1_{(s, t)}` is integrable on `[0, t]`. -/
private theorem integrableOn_indicator_Ioo (hq : IntegrableOn q (Icc s t)) :
    IntegrableOn ((Ioo s t).indicator q) (Icc 0 t) :=
  ((hq.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo).integrableOn

/-- The cut-off potential `q 1_{(s, t)}` vanishes after time `t`. -/
private theorem indicator_Ioo_ae_eq_zero :
    ∀ᵐ u ∂volume.restrict (Ioi t), (Ioo s t).indicator q u = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact indicator_of_notMem (fun h : u ∈ Ioo s t ↦ (lt_asymm h.2 hu).elim) q

/-- The infinite-time transmission coefficient of `q 1_{(s, t)}`, `0 ≤ s ≤ t`, is the
transmission coefficient `a_{s→t}` of the translated potential `q(s + ·)` at time `t - s`, in the
closed upper half-plane. -/
theorem diracScatteringALimit_indicator_Ioo (hq : IntegrableOn q (Icc s t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (hz : 0 ≤ z.im) :
    diracScatteringALimit ((Ioo s t).indicator q) z =
      diracScatteringA (fun u ↦ q (s + u)) (t - s) z := by
  rw [diracScatteringALimit_eq_diracScatteringA_of_ae_eq_zero
    (integrableOn_indicator_Ioo hq) (hs.trans hst) hz indicator_Ioo_ae_eq_zero]
  exact (diracScatteringA_and_B_indicator_Ioo hq hs hst z).1

/-- **The non-linear Fourier transform of a cut-off potential.** For `0 ≤ s ≤ t` and `Im z ≥ 0`,
`(q 1_{(s, t)})⌃(z) = e^{2isz} b_{s→t}(z) / a_{s→t}(z)`, where `a_{s→t}`, `b_{s→t}` are the
scattering functions of the translated potential `q(s + ·)` at time `t - s`. -/
theorem diracScatteringRhoLimit_indicator_Ioo (hq : IntegrableOn q (Icc s t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (hz : 0 ≤ z.im) :
    diracScatteringRhoLimit ((Ioo s t).indicator q) z =
      exp (2 * I * (s * z)) *
        (diracScatteringB (fun u ↦ q (s + u)) (t - s) z /
          diracScatteringA (fun u ↦ q (s + u)) (t - s) z) := by
  rw [diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero
    (integrableOn_indicator_Ioo hq) (hs.trans hst) hz indicator_Ioo_ae_eq_zero,
    diracScatteringRho_def, diracScatteringB_div_A_indicator_Ioo hq hs hst z]

end TauCeti
