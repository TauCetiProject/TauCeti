/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Uniform convergence of the reflection numerator of a Dirac system

Let `q` be square-integrable on `[0, ∞)` and `η > 0`. On the half-plane `{Im z ≥ η}` the
transmission coefficients are bounded uniformly in time, `|a(t, z)| ≤ exp (‖q‖² / η)`
(`TauCeti.norm_diracScatteringA_le_exp`, from `log |a(t, z)| ≤ ‖q‖² / Im z`), and so is their limit
(`TauCeti.norm_diracScatteringALimit_le_exp`). Since `a(t, ·) → a(∞, ·)` and
`ρ(t, ·) → ρ(∞, ·)` uniformly there and `|ρ(∞, ·)| ≤ 1`, the reflection numerators
`b(t, ·) = ρ(t, ·) a(t, ·)` converge to `b(∞, ·) = ρ(∞, ·) a(∞, ·)` uniformly on `{Im z ≥ η}`
(`TauCeti.tendstoUniformlyOn_diracScatteringB`), and so locally uniformly on the open upper
half-plane (`TauCeti.tendstoLocallyUniformlyOn_diracScatteringB`).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ} {η : ℝ}

/-- **A uniform bound on the transmission coefficients.** For `q` square-integrable on `[0, ∞)`,
`t ≥ 0` and `Im z ≥ η > 0`, `|a(t, z)| ≤ exp (‖q‖² / η)`. -/
theorem norm_diracScatteringA_le_exp (hq : MemLp q 2 (volume.restrict (Ici 0))) {t : ℝ}
    (ht : 0 ≤ t) (hη : 0 < η) (hz : η ≤ z.im) :
    ‖diracScatteringA q t z‖ ≤ Real.exp (lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η) := by
  have hz' : 0 < z.im := hη.trans_le hz
  have hqt : MemLp q 2 (volume.restrict (Icc 0 t)) :=
    hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hne := diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) ht
    hz'.le
  rw [← Real.exp_log (norm_pos_iff.2 hne)]
  refine Real.exp_le_exp.2 ((log_norm_diracScatteringA_le_lpNorm_sq_div hqt ht hz').trans ?_)
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg
    (lpNorm_mono_measure hq (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) 2)
      hz'.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hη hz)

/-- For `q` square-integrable on `[0, ∞)` and `Im z ≥ η > 0`, `|a(∞, z)| ≤ exp (‖q‖² / η)`. -/
theorem norm_diracScatteringALimit_le_exp (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hη : 0 < η) (hz : η ≤ z.im) :
    ‖diracScatteringALimit q z‖ ≤ Real.exp (lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η) := by
  refine le_of_tendsto (tendsto_diracScatteringA hq (hη.trans_le hz)).norm ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_diracScatteringA_le_exp hq ht hη hz

/-- **Uniform convergence of the reflection numerators.** For `q` square-integrable on `[0, ∞)`
and `η > 0`, `b(t, ·) → b(∞, ·)` uniformly on the half-plane `{Im z ≥ η}`. -/
theorem tendstoUniformlyOn_diracScatteringB (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hη : 0 < η) :
    TendstoUniformlyOn (fun t z ↦ diracScatteringB q t z) (diracScatteringBLimit q)
      atTop {z | η ≤ z.im} := by
  set K := Real.exp (lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η)
  have hK : 0 < K := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hρ := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_diracScatteringRho hq hη)
    (ε / (2 * K)) (by positivity)
  have ha := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_diracScatteringA hq hη)
    (ε / 2) (half_pos hε)
  filter_upwards [hρ, ha, eventually_ge_atTop (0 : ℝ)] with t hρt hat ht z hz
  have hz' : η ≤ z.im := hz
  have hpos : 0 < z.im := hη.trans_le hz'
  have hne := diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) ht
    hpos.le
  have hb : diracScatteringB q t z = diracScatteringRho q t z * diracScatteringA q t z := by
    rw [diracScatteringRho_def, div_mul_cancel₀ _ hne]
  have hρ1 := norm_diracScatteringRhoLimit_le_one hq hpos
  have haK := norm_diracScatteringA_le_exp hq ht hη hz'
  have h1 := hρt z hz
  have h2 := hat z hz
  rw [dist_eq_norm] at h1 h2 ⊢
  rw [hb, diracScatteringBLimit_def]
  calc ‖diracScatteringRhoLimit q z * diracScatteringALimit q z -
        diracScatteringRho q t z * diracScatteringA q t z‖
      = ‖(diracScatteringRhoLimit q z - diracScatteringRho q t z) * diracScatteringA q t z +
          diracScatteringRhoLimit q z * (diracScatteringALimit q z - diracScatteringA q t z)‖ := by
        ring_nf
    _ ≤ ‖diracScatteringRhoLimit q z - diracScatteringRho q t z‖ * ‖diracScatteringA q t z‖ +
          ‖diracScatteringRhoLimit q z‖ * ‖diracScatteringALimit q z - diracScatteringA q t z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ < ε / (2 * K) * K + 1 * (ε / 2) := by
        refine add_lt_add_of_lt_of_le ?_ ?_
        · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 haK (norm_nonneg _) hK
        · exact mul_le_mul hρ1 h2.le (norm_nonneg _) zero_le_one
    _ = ε := by field_simp; ring

/-- For `q` square-integrable on `[0, ∞)`, `b(t, ·) → b(∞, ·)` locally uniformly on the open
upper half-plane. -/
theorem tendstoLocallyUniformlyOn_diracScatteringB (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    TendstoLocallyUniformlyOn (fun t z ↦ diracScatteringB q t z) (diracScatteringBLimit q)
      atTop {z | 0 < z.im} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z hz ↦ ?_
  have hz' : 0 < z.im := hz
  refine ⟨{w | z.im / 2 ≤ w.im}, mem_nhdsWithin_of_mem_nhds ?_,
    tendstoUniformlyOn_diracScatteringB hq (half_pos hz')⟩
  exact mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds (half_lt_self hz'))
    fun _ hw ↦ le_of_lt hw

end TauCeti
