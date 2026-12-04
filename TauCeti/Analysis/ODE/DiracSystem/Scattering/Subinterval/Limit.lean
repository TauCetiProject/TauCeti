/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Limit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval.Basic

/-!
# Infinite-time scattering data of a potential supported on a subinterval

If the potential vanishes almost everywhere after time `T ≥ 0`, then in the closed upper
half-plane the infinite-time reflection ratio `ρ_q(z)` is the finite-time ratio
`b(T, z) / a(T, z)` (`TauCeti.diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero`), and
the transmission coefficient is `a(T, z)`
(`TauCeti.diracScatteringALimit_eq_diracScatteringA_of_ae_eq_zero`).

For the cut-off potential `q 1_{(s, t)}`, which is integrable when `q` is integrable on `[s, t]`
(`TauCeti.integrable_indicator_Ioo`), and `0 ≤ s ≤ t`, this file deduces the scattering data of
the subinterval: the transmission coefficient is `a_{s→t}` and the non-linear Fourier transform is
`ρ_{q 1_{(s, t)}}(z) = e^{2isz} b_{s→t}(z) / a_{s→t}(z)`, where `a_{s→t}`, `b_{s→t}` are the
scattering functions of the translated potential `q(s + ·)` at time `t - s`
(`TauCeti.diracScatteringALimit_indicator_Ioo`, `TauCeti.diracScatteringRhoLimit_indicator_Ioo`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. 199 (2024), 741–793, Section 9.
-/

public noncomputable section

open Complex MeasureTheory Set Filter

namespace TauCeti

variable {q : ℝ → ℂ} {s t : ℝ} {z : ℂ}

/-- The cut-off potential `q 1_{(s, t)}` is integrable if `q` is integrable on `[s, t]`. -/
theorem integrable_indicator_Ioo (hq : IntegrableOn q (Icc s t)) :
    Integrable ((Ioo s t).indicator q) :=
  (hq.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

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
    (integrable_indicator_Ioo hq).integrableOn (hs.trans hst) hz indicator_Ioo_ae_eq_zero]
  exact (diracScatteringA_and_B_indicator_Ioo hq hs hst z).1

/-- **The non-linear Fourier transform of a cut-off potential.** For `0 ≤ s ≤ t` and `Im z ≥ 0`,
`ρ_{q 1_{(s, t)}}(z) = e^{2isz} b_{s→t}(z) / a_{s→t}(z)`, where `a_{s→t}`, `b_{s→t}` are the
scattering functions of the translated potential `q(s + ·)` at time `t - s`. -/
theorem diracScatteringRhoLimit_indicator_Ioo (hq : IntegrableOn q (Icc s t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (hz : 0 ≤ z.im) :
    diracScatteringRhoLimit ((Ioo s t).indicator q) z =
      exp (2 * I * (s * z)) *
        (diracScatteringB (fun u ↦ q (s + u)) (t - s) z /
          diracScatteringA (fun u ↦ q (s + u)) (t - s) z) := by
  rw [diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero
    (integrable_indicator_Ioo hq).integrableOn (hs.trans hst) hz indicator_Ioo_ae_eq_zero,
    diracScatteringRho_def, diracScatteringB_div_A_indicator_Ioo hq hs hst z]

end TauCeti
