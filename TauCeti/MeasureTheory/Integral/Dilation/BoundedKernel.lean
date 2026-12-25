/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Averages against a bounded kernel spread out by a large factor

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`. Let the kernel
`φ` be essentially bounded and continuous at `0`, and let `f` be integrable. The averages
`∫ y, φ (z - s • y) • f y ∂μ` converge to `φ 0 • ∫ f` as `s → 0⁺` and `z → 0`, by dominated
convergence. With `s = t⁻¹` and `z = t⁻¹ • x`, this describes the convolution of `f` with the
dilate `(t ^ n)⁻¹ • φ (t⁻¹ • ·)`, multiplied by `t ^ n`, for `t → ∞` and `x` small compared to `t`.
The opposite limit `t → 0⁺`, for an integrable kernel and a bounded function, is
`TauCeti.tendsto_integral_comp_inv_smul_smul` in `TauCeti.MeasureTheory.Integral.Dilation`.

## Main results

* `MeasureTheory.MemLp.tendsto_integral_comp_sub_smul_smul`: the convergence of these averages.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {E 𝕜 V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  {φ : E → 𝕜} {f : E → V}

/-- **Averages against a kernel spread out by a large factor.** Let `φ` be essentially bounded and
continuous at `0`, and let `f` be integrable. Then `∫ y, φ (z - s • y) • f y ∂μ` converges to
`φ 0 • ∫ f` as `s → 0⁺` and `z → 0`. -/
theorem MemLp.tendsto_integral_comp_sub_smul_smul
    (hφ : MemLp φ ∞ μ) (hφc : ContinuousAt φ 0) (hf : Integrable f μ) :
    Tendsto (fun p : ℝ × E ↦ ∫ y, φ (p.2 - p.1 • y) • f y ∂μ) (𝓝[>] 0 ×ˢ 𝓝 0)
      (𝓝 (φ 0 • ∫ y, f y ∂μ)) := by
  have : SMulCommClass ℝ 𝕜 V := (ContinuousConstSMul.smulCommClass_real 𝕜 V).symm
  have hq {p : ℝ × E} (hp : 0 < p.1) :
      QuasiMeasurePreserving (fun y ↦ p.2 - p.1 • y) μ μ :=
    (Measure.measurePreserving_sub_left μ p.2).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul μ hp.ne')
  have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 0, 0 < p.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  rw [← integral_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ lpNorm φ ∞ μ * ‖f y‖)
    (hpos.mono fun p hp ↦ (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving (hq hp)).smul
      hf.aestronglyMeasurable) (hpos.mono fun p hp ↦ ?_) (hf.norm.const_mul _)
    (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [(hq hp).ae (ae_le_lpNorm_exponent_top hφ)] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  · have hc : Continuous fun p : ℝ × E ↦ p.2 - p.1 • y := by fun_prop
    have h : Tendsto (fun p : ℝ × E ↦ p.2 - p.1 • y) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) :=
      (hc.tendsto' (0, 0) 0 (by simp)).mono_left
        (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    exact (hφc.tendsto.comp h).smul_const (f y)

end MeasureTheory
