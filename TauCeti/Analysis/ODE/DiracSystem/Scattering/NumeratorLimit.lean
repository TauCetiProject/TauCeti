/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.BoundaryTransmission
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Limit
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Analysis.Complex.UpperHalfPlane.LocallyUniform

/-!
# The infinite-time reflection numerator

For a potential `q` square-integrable on `[0, ∞)` and `Im z > 0`, the scattering functions
`a(t, z)`, `b(t, z)` and the reflection ratio `ρ(t, z) = b(t, z) / a(t, z)` converge as `t → ∞`
to `a(∞, z)` (`TauCeti.diracScatteringALimit`) and `ρ(∞, z)` (`TauCeti.diracScatteringRhoLimit`).
This file adds the limit `b(∞, z) = ρ(∞, z) a(∞, z)` of the reflection numerator
(`TauCeti.diracScatteringBLimit`), so that `ρ(∞, ·) = b(∞, ·) / a(∞, ·)` everywhere, and proves
on the upper half-plane:

* `b(t, z) → b(∞, z)` (`TauCeti.tendsto_diracScatteringB`), and `b(∞, ·)` is holomorphic;
* `b(t, ·) → b(∞, ·)` uniformly on every half-plane `{Im z ≥ η}`, `η > 0`
  (`TauCeti.tendstoUniformlyOn_diracScatteringB`), since there `a(t, ·)` and `ρ(t, ·)` converge
  uniformly, `|a(t, z)| ≤ exp (‖q‖² / η)` and `|ρ(∞, z)| ≤ 1`; hence locally uniformly on the
  open upper half-plane (`TauCeti.tendstoLocallyUniformlyOn_diracScatteringB`);
* `|a(∞, z)|² - |b(∞, z)|² ≥ 1`, hence `|b(∞, z)| < |a(∞, z)|` and `|ρ(∞, z)| < 1`
  (`TauCeti.one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq`,
  `TauCeti.norm_diracScatteringRhoLimit_lt_one`);
* for almost every `x ∈ ℝ`, `b(∞, ·)` has the nontangential limit `ρ*(x) a(∞, x)` through cones of
  every aperture, where `ρ*` is the boundary function of `ρ(∞, ·)` and `a(∞, x)` the boundary
  transmission (`TauCeti.ae_tendsto_nontangentialFilter_diracScatteringBLimit`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-- The infinite-time reflection numerator `b(∞, z) = ρ(∞, z) a(∞, z)`. For a potential
square-integrable on the positive half-line and `Im z > 0` it is the limit of `b(t, z)`
(`TauCeti.tendsto_diracScatteringB`). -/
def diracScatteringBLimit (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  diracScatteringRhoLimit q z * diracScatteringALimit q z

/-- The defining formula of `TauCeti.diracScatteringBLimit`. -/
theorem diracScatteringBLimit_def (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringBLimit q z = diracScatteringRhoLimit q z * diracScatteringALimit q z :=
  (rfl)

/-- The infinite-time reflection numerator of the zero potential is zero. -/
@[simp]
theorem diracScatteringBLimit_zero_potential (z : ℂ) : diracScatteringBLimit 0 z = 0 := by
  simp [diracScatteringBLimit_def]

/-- The infinite-time reflection numerator depends only on the almost-everywhere class of the
potential on the positive half-line. -/
theorem diracScatteringBLimit_congr_ae {p : ℝ → ℂ} (he : q =ᵐ[volume.restrict (Ici 0)] p)
    (z : ℂ) : diracScatteringBLimit q z = diracScatteringBLimit p z := by
  rw [diracScatteringBLimit_def, diracScatteringBLimit_def, diracScatteringRhoLimit_congr_ae he,
    diracScatteringALimit_congr_ae he]

/-- The infinite-time reflection ratio is `b(∞, z) / a(∞, z)`. -/
theorem diracScatteringRhoLimit_eq_div (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringRhoLimit q z = diracScatteringBLimit q z / diracScatteringALimit q z := by
  rw [diracScatteringBLimit_def, mul_div_cancel_right₀ _ (diracScatteringALimit_ne_zero q z)]

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- For a square-integrable potential and `Im z > 0`, `b(t, z) → b(∞, z)` as `t → ∞`. -/
theorem tendsto_diracScatteringB (hz : 0 < z.im) :
    Tendsto (fun t ↦ diracScatteringB q t z) atTop (𝓝 (diracScatteringBLimit q z)) := by
  refine ((tendsto_diracScatteringRho hq hz).mul (tendsto_diracScatteringA hq hz)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact diracScatteringRho_mul_diracScatteringA (hq.integrableOn_Icc_of_Ici one_le_two) ht hz.le

/-- **Uniform convergence of the reflection numerators.** For a square-integrable potential and
`η > 0`, `b(t, ·) → b(∞, ·)` uniformly on the half-plane `{Im z ≥ η}`. -/
theorem tendstoUniformlyOn_diracScatteringB {η : ℝ} (hη : 0 < η) :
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
  have hρ1 := norm_diracScatteringRhoLimit_le_one hq hpos
  have haK := norm_diracScatteringA_le_exp hq ht hη hz'
  have h1 := hρt z hz
  have h2 := hat z hz
  rw [dist_eq_norm] at h1 h2 ⊢
  rw [← diracScatteringRho_mul_diracScatteringA (hq.integrableOn_Icc_of_Ici one_le_two) ht
    hpos.le, diracScatteringBLimit_def]
  calc ‖diracScatteringRhoLimit q z * diracScatteringALimit q z -
        diracScatteringRho q t z * diracScatteringA q t z‖
      = ‖(diracScatteringRhoLimit q z - diracScatteringRho q t z) * diracScatteringA q t z +
          diracScatteringRhoLimit q z * (diracScatteringALimit q z - diracScatteringA q t z)‖ := by
        congr 1; ring
    _ ≤ ‖diracScatteringRhoLimit q z - diracScatteringRho q t z‖ * ‖diracScatteringA q t z‖ +
          ‖diracScatteringRhoLimit q z‖ * ‖diracScatteringALimit q z - diracScatteringA q t z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ < ε / (2 * K) * K + 1 * (ε / 2) := by
        refine add_lt_add_of_lt_of_le ?_ ?_
        · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 haK (norm_nonneg _) hK
        · exact mul_le_mul hρ1 h2.le (norm_nonneg _) zero_le_one
    _ = ε := by field_simp; ring

/-- For a square-integrable potential, `b(t, ·) → b(∞, ·)` locally uniformly on the open upper
half-plane. -/
theorem tendstoLocallyUniformlyOn_diracScatteringB :
    TendstoLocallyUniformlyOn (fun t z ↦ diracScatteringB q t z) (diracScatteringBLimit q)
      atTop {z | 0 < z.im} :=
  tendstoLocallyUniformlyOn_of_forall_tendstoUniformlyOn_le_im fun _ hη ↦
    tendstoUniformlyOn_diracScatteringB hq hη

/-- For a square-integrable potential, `b(∞, ·)` is holomorphic on the upper half-plane. -/
theorem differentiableOn_diracScatteringBLimit :
    DifferentiableOn ℂ (diracScatteringBLimit q) {z | 0 < z.im} :=
  (differentiableOn_diracScatteringRhoLimit hq).mul (differentiableOn_diracScatteringALimit hq)

/-- For a square-integrable potential and `Im z > 0`, `|a(∞, z)|² - |b(∞, z)|² ≥ 1`. -/
theorem one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq (hz : 0 < z.im) :
    1 ≤ ‖diracScatteringALimit q z‖ ^ 2 - ‖diracScatteringBLimit q z‖ ^ 2 := by
  refine ge_of_tendsto (((tendsto_diracScatteringA hq hz).norm.pow 2).sub
    ((tendsto_diracScatteringB hq hz).norm.pow 2)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact one_le_norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq
    (hq.integrableOn_Icc_of_Ici one_le_two) ht hz.le

/-- For a square-integrable potential and `Im z > 0`, `|b(∞, z)| < |a(∞, z)|`. -/
theorem norm_diracScatteringBLimit_lt_norm_diracScatteringALimit (hz : 0 < z.im) :
    ‖diracScatteringBLimit q z‖ < ‖diracScatteringALimit q z‖ := by
  have h := one_le_norm_diracScatteringALimit_sq_sub_norm_diracScatteringBLimit_sq hq hz
  nlinarith [norm_nonneg (diracScatteringBLimit q z), norm_nonneg (diracScatteringALimit q z)]

/-- For a square-integrable potential, the non-linear Fourier transform has norm strictly less
than one on the upper half-plane. -/
theorem norm_diracScatteringRhoLimit_lt_one (hz : 0 < z.im) :
    ‖diracScatteringRhoLimit q z‖ < 1 := by
  rw [diracScatteringRhoLimit_eq_div, norm_div,
    div_lt_one (norm_pos_iff.2 (diracScatteringALimit_ne_zero q z))]
  exact norm_diracScatteringBLimit_lt_norm_diracScatteringALimit hq hz

/-- **Boundary values of the reflection numerator.** For a square-integrable potential, for almost
every `x`, `b(∞, ·)` tends to `ρ*(x) a(∞, x)` through every nontangential cone at `x`, where `ρ*` is
the boundary function of `ρ(∞, ·)` and `a(∞, x)` is the boundary transmission. -/
theorem ae_tendsto_nontangentialFilter_diracScatteringBLimit :
    ∀ᵐ x : ℝ, ∀ α : ℝ, Tendsto (diracScatteringBLimit q) (nontangentialFilter α x)
      (𝓝 (upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x *
        diracScatteringABoundary q x)) := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
      (differentiableOn_diracScatteringRhoLimit hq)
      (fun _ hz ↦ norm_diracScatteringRhoLimit_le_one hq hz),
    ae_ne_zero_and_tendsto_nontangentialFilter_diracScatteringABoundary hq] with x hρ ha α
  exact (hρ α).mul (ha.2 α)

end TauCeti
