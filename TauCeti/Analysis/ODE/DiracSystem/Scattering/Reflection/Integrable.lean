/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.Analysis.ODE.DiracSystem.Scattering.UniformLimit
import TauCeti.Analysis.Normed.Field.Basic

/-!
# Uniform Dirac reflection limits for integrable potentials

A potential integrable on the positive half-line has a continuous reflection limit on the
closed upper half-plane, including the real axis. Uniform convergence retains the explicit
tail bound for the scattering coefficients. The limit vanishes at closed-half-plane infinity.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace TauCeti

variable {q : ℝ → ℂ}

private theorem tendsto_zero_of_tendstoUniformlyOn_diracScatteringRho {R : ℂ → ℂ}
    (hq : IntegrableOn q (Ici 0))
    (hR : TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) R atTop {z | 0 ≤ z.im}) :
    Tendsto R (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) := by
  apply (hR.tendstoUniformlyOnFilter.mono_right inf_le_right).tendsto_of_eventually_tendsto
    (L := fun _ ↦ 0) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hqt : IntegrableOn q (Icc 0 t) := hq.mono_set Icc_subset_Ici_self
  have hB := (tendsto_diracScatteringA_diracScatteringB_cocompact hqt ht).snd_nhds
  refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hB.norm)
  have hzmem : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}, 0 ≤ z.im :=
    mem_inf_of_right (by simp)
  filter_upwards [hzmem] with z hz
  rw [diracScatteringRho_def, norm_div]
  exact div_le_self (norm_nonneg _) (one_le_norm_diracScatteringA hqt ht hz)

/-- The finite reflection ratios for an integrable half-line potential converge uniformly to a
continuous function on the closed upper half-plane. The limit vanishes at infinity there and
the cutoff error is bounded by the difference of the exponential potential masses. -/
theorem exists_tendstoUniformlyOn_diracScatteringRho_of_integrable
    (hq : IntegrableOn q (Ici 0)) :
    ∃ R : ℂ → ℂ, ContinuousOn R {z | 0 ≤ z.im} ∧
      TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) R atTop {z | 0 ≤ z.im} ∧
      Tendsto R (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) ∧
      ∀ t : ℝ, ∀ z : ℂ, 0 ≤ t → 0 ≤ z.im →
        ‖R z - diracScatteringRho q t z‖ ≤
          Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  obtain ⟨F, hF, herror⟩ := exists_tendstoUniformlyOn_diracScattering hq
  let R (z : ℂ) := (F z).2 / (F z).1
  have hA (z : ℂ) (hz : 0 ≤ z.im) : 1 ≤ ‖(F z).1‖ := by
    apply ge_of_tendsto (hF.tendsto_at hz |>.fst_nhds.norm)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact one_le_norm_diracScatteringA (hq.mono_set Icc_subset_Ici_self) ht hz
  have hcompare (t : ℝ) (z : ℂ) (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
      ‖R z - diracScatteringRho q t z‖ ≤
        ‖(F z).2 - diracScatteringB q t z‖ + ‖(F z).1 - diracScatteringA q t z‖ := by
    have hqt : IntegrableOn q (Icc 0 t) := hq.mono_set Icc_subset_Ici_self
    rw [diracScatteringRho_def]
    exact norm_div_sub_div_le_of_one_le_norm (hA z hz)
      (norm_diracScatteringB_lt_norm_diracScatteringA hqt ht hz).le
  have hR : TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z) R atTop {z | 0 ≤ z.im} := by
    have h := Metric.tendstoUniformlyOn_iff.mp hF
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), h (ε / 2) (half_pos hε)] with t ht hclose z hz
    have hdist := hclose z hz
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm_sub, dist_eq_norm_sub] at hdist
    rw [dist_eq_norm_sub]
    exact (hcompare t z ht hz).trans_lt (by linarith [hdist.1, hdist.2])
  refine ⟨R, hR.continuousOn (Eventually.frequently ?_), hR,
    tendsto_zero_of_tendstoUniformlyOn_diracScatteringRho hq hR, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact continuousOn_diracScatteringRho (hq.mono_set Icc_subset_Ici_self) ht
  · intro t z ht hz
    refine (hcompare t z ht hz).trans ?_
    simpa only [← norm_sub_rev (diracScatteringA q t z),
      ← norm_sub_rev (diracScatteringB q t z), add_comm] using herror t z ht hz

/-- The finite reflection ratios converge uniformly to their pointwise limit on the closed
upper half-plane for a right-half-line integrable potential. -/
theorem tendstoUniformlyOn_limUnder_diracScatteringRho_of_integrable
    (hq : IntegrableOn q (Ici 0)) :
    TendstoUniformlyOn (fun t z ↦ diracScatteringRho q t z)
      (fun z ↦ limUnder atTop (fun t ↦ diracScatteringRho q t z)) atTop {z | 0 ≤ z.im} := by
  obtain ⟨R, -, hR, -, -⟩ := exists_tendstoUniformlyOn_diracScatteringRho_of_integrable hq
  exact hR.congr_right fun z hz ↦ ((hR.tendsto_at hz).limUnder_eq).symm

/-- The pointwise reflection limit of an integrable potential is continuous on the closed
upper half-plane. -/
theorem continuousOn_limUnder_diracScatteringRho_of_integrable
    (hq : IntegrableOn q (Ici 0)) :
    ContinuousOn (fun z ↦ limUnder atTop (fun t ↦ diracScatteringRho q t z)) {z | 0 ≤ z.im} := by
  obtain ⟨R, hc, hR, -, -⟩ := exists_tendstoUniformlyOn_diracScatteringRho_of_integrable hq
  exact hc.congr fun z hz ↦ (hR.tendsto_at hz).limUnder_eq

/-- The pointwise reflection limit of an integrable potential vanishes at infinity in the closed
upper half-plane. -/
theorem tendsto_limUnder_diracScatteringRho_cocompact_of_integrable
    (hq : IntegrableOn q (Ici 0)) :
    Tendsto (fun z ↦ limUnder atTop (fun t ↦ diracScatteringRho q t z))
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) :=
  tendsto_zero_of_tendstoUniformlyOn_diracScatteringRho hq
    (tendstoUniformlyOn_limUnder_diracScatteringRho_of_integrable hq)

/-- The error in approximating the pointwise reflection limit is bounded by the difference
of the exponential potential masses. -/
theorem norm_limUnder_diracScatteringRho_sub_le_of_integrable
    (hq : IntegrableOn q (Ici 0)) {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hz : 0 ≤ z.im) :
    ‖limUnder atTop (fun s ↦ diracScatteringRho q s z) - diracScatteringRho q t z‖ ≤
      Real.exp (∫ r in Ioi (0 : ℝ), ‖q r‖) - Real.exp (∫ r in (0 : ℝ)..t, ‖q r‖) := by
  obtain ⟨R, -, hR, -, herr⟩ := exists_tendstoUniformlyOn_diracScatteringRho_of_integrable hq
  rw [(hR.tendsto_at hz).limUnder_eq]
  exact herr t z ht hz

end TauCeti
