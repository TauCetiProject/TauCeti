/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.RemovablePoint
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Isolated logarithmic singularities in the plane and the distributional Laplacian

Let `Ω ⊆ ℂ` be open and let `u` be a function with a logarithmic singularity at a point `p`:
`u(z) - log ‖z - p‖ • c` has a limit as `z → p`, for some vector `c`. If `u` is `C²` on `Ω \ {p}`
and its pointwise Laplacian is locally integrable on `Ω`, then the distributional Laplacian of `u`
on `Ω` is `Δu + 2π c δ_p`:

`∫ Δφ • u = ∫ φ • Δu + 2π φ(p) • c` for every test function `φ` on `Ω`.

So the source of `u` at `p` is read off from its leading term, without estimates for the
derivatives of `u`. This applies to Green functions of operators `Δ + V` in two variables with a
continuous potential `V`: off the pole `Δu = -V u`, which is at most logarithmic at the pole.

## Main results

* `ContinuousOn.locallyIntegrableOn_of_tendsto_sub_log`: a function that is continuous off `p` with
  a logarithmic singularity at `p` is locally integrable.
* `ContDiffOn.integral_laplacian_smul_eq_add_of_tendsto_sub_log`: the distributional Laplacian of a
  function with a logarithmic singularity, with
  `ContDiffOn.integral_laplacian_smul_eq_add_of_tendsto_sub_log_complex` for complex-valued test
  functions.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.1, Theorem 1 (the case `n = 2`), for
  the logarithm itself.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace Topology
open scoped Distributions Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens ℂ} {u : ℂ → F} {p : ℂ}
  {c b : F}

private theorem locallyIntegrable_log_norm_sub_right (p : ℂ) :
    LocallyIntegrable fun z ↦ Real.log ‖z - p‖ := by
  simpa only [norm_sub_rev p] using locallyIntegrable_log_norm_sub (μ := volume) p

/-- Removing the logarithm from a function with a logarithmic singularity at `p`, and filling in
the limit at `p`, gives a continuous function. -/
private theorem continuousOn_update_sub_log (hu : ContinuousOn u (Ω \ {p}))
    (hlog : Tendsto (fun z ↦ u z - Real.log ‖z - p‖ • c) (𝓝[≠] p) (𝓝 b)) :
    ContinuousOn (Function.update (fun z ↦ u z - Real.log ‖z - p‖ • c) p b) Ω := by
  refine continuousOn_update_iff.2 ⟨hu.sub (ContinuousOn.smul (fun z hz ↦ ?_) continuousOn_const),
    fun _ ↦ hlog.mono_left (nhdsWithin_mono _ fun z hz ↦ hz.2)⟩
  exact ((continuous_id.sub continuous_const).norm.continuousAt.log
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hz.2))).continuousWithinAt

/-- A function on an open set `Ω ⊆ ℂ` that is continuous off a point `p` and has a logarithmic
singularity at `p` is locally integrable on `Ω`. -/
theorem _root_.ContinuousOn.locallyIntegrableOn_of_tendsto_sub_log (hu : ContinuousOn u (Ω \ {p}))
    (hlog : Tendsto (fun z ↦ u z - Real.log ‖z - p‖ • c) (𝓝[≠] p) (𝓝 b)) :
    LocallyIntegrableOn u Ω := by
  have hv := (continuousOn_update_sub_log hu hlog).locallyIntegrableOn (μ := volume)
    Ω.isOpen.measurableSet
  have hl : LocallyIntegrable (fun z ↦ Real.log ‖z - p‖ • c) :=
    fun z ↦ (locallyIntegrable_log_norm_sub_right p z).imp fun _ h ↦ ⟨h.1, h.2.smul_const c⟩
  refine (hv.add (hl.locallyIntegrableOn _)).congr ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with z hz
  simp [Function.update_of_ne hz]

/-- Off `p`, removing a logarithm with pole `p` keeps `C²` regularity and the Laplacian. -/
private theorem contDiffAt_and_laplacian_update_sub_log (c b : F) {z : ℂ} (hz : z ≠ p)
    (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 2 (Function.update (fun z ↦ u z - Real.log ‖z - p‖ • c) p b) z ∧
      Δ (Function.update (fun z ↦ u z - Real.log ‖z - p‖ • c) p b) z = Δ u z := by
  have hharm := harmonicOnNhd_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex p z hz
  have hcongr : Function.update (fun z ↦ u z - Real.log ‖z - p‖ • c) p b =ᶠ[𝓝 z]
      fun z ↦ u z - Real.log ‖z - p‖ • c := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact Function.update_of_ne hw _ _
  have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log ‖z - p‖ • c) z := hharm.1.smul contDiffAt_const
  have h0 : Δ (fun z ↦ Real.log ‖z - p‖ • c) z = 0 := by
    simpa [Function.comp_def] using
      (hharm.comp_CLM ((ContinuousLinearMap.id ℝ ℝ).smulRight c)).2.self_of_nhds
  exact ⟨(hu.sub hlog).congr_of_eventuallyEq hcongr,
    (laplacian_congr_nhds hcongr).self_of_nhds.trans <|
      (hu.laplacian_sub hlog).trans (by rw [h0, sub_zero])⟩

/-- **The distributional Laplacian of a function with a logarithmic singularity.** Let `Ω ⊆ ℂ` be
open, `p` a point, and let `u` be `C²` on `Ω \ {p}` with `Δu` locally integrable on `Ω`. If
`u(z) - log ‖z - p‖ • c` has a limit as `z → p`, then for every test function `φ` on `Ω`,
`∫ Δφ • u = ∫ φ • Δu + 2π φ(p) • c`: the distributional Laplacian of `u` on `Ω` is
`Δu + 2π c δ_p`. -/
theorem _root_.ContDiffOn.integral_laplacian_smul_eq_add_of_tendsto_sub_log [CompleteSpace F]
    (hu : ContDiffOn ℝ 2 u (Ω \ {p}))
    (hlog : Tendsto (fun z ↦ u z - Real.log ‖z - p‖ • c) (𝓝[≠] p) (𝓝 b))
    (hΔ : LocallyIntegrableOn (Δ u) Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z • u z = (∫ z, φ z • Δ u z) + (2 * π * φ p) • c := by
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  -- `v` is `u` without its logarithm; it is continuous on `Ω` and has the same Laplacian.
  set v := Function.update (fun z ↦ u z - Real.log ‖z - p‖ • c) p b with hv
  have hΔae : ∀ᵐ z, z ∈ (Ω : Set ℂ) → Δ u z = Δ v z := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with z hz hzΩ
    exact ((contDiffAt_and_laplacian_update_sub_log c b hz
      (hu.contDiffAt ((Ω.isOpen.sdiff isClosed_singleton).mem_nhds ⟨hzΩ, hz⟩))).2).symm
  have hvc := continuousOn_update_sub_log hu.continuousOn hlog
  have hv2 : ContDiffOn ℝ 2 v (Ω \ {p}) := fun z hz ↦ (contDiffAt_and_laplacian_update_sub_log c b
    hz.2 (hu.contDiffAt ((Ω.isOpen.sdiff isClosed_singleton).mem_nhds hz))).1.contDiffWithinAt
  have h := hv2.integral_laplacian_smul_eq_integral_smul_laplacian_of_continuousOn (μ := volume)
    (by simp [Complex.finrank_real_complex]) hvc
    (hΔ.congr ((ae_restrict_iff' Ω.isOpen.measurableSet).2 hΔae)) φ
  have hint : Integrable fun z ↦ (Δ (φ : ℂ → ℝ) z * Real.log ‖z - p‖) • c :=
    (φ.integrable_laplacian_smul (by simp)
      ((locallyIntegrable_log_norm_sub_right p).locallyIntegrableOn _)).smul_const c
  calc ∫ z, Δ (φ : ℂ → ℝ) z • u z
      = ∫ z, Δ (φ : ℂ → ℝ) z • v z + (Δ (φ : ℂ → ℝ) z * Real.log ‖z - p‖) • c := by
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with z hz
        rw [hv, Function.update_of_ne hz, smul_sub, smul_smul, sub_add_cancel]
    _ = (∫ z, φ z • Δ v z) + (2 * π * φ p) • c := by
        rw [integral_add (φ.integrable_laplacian_smul (by simp)
          (hvc.locallyIntegrableOn Ω.isOpen.measurableSet)) hint, h, integral_smul_const,
          integral_laplacian_mul_log_norm_sub hφ φ.hasCompactSupport]
    _ = (∫ z, φ z • Δ u z) + (2 * π * φ p) • c := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hΔae] with z hz
        by_cases hzΩ : z ∈ (Ω : Set ℂ)
        · rw [hz hzΩ]
        · simp [φ.zero_on_compl hzΩ]

/-- **The distributional Laplacian of a function with a logarithmic singularity, against
complex-valued test functions.** This is
`ContDiffOn.integral_laplacian_smul_eq_add_of_tendsto_sub_log` for a function with values in a
complex Banach space and a test function `φ` with values in `ℂ`. -/
theorem _root_.ContDiffOn.integral_laplacian_smul_eq_add_of_tendsto_sub_log_complex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {u : ℂ → F} {c b : F}
    (hu : ContDiffOn ℝ 2 u (Ω \ {p}))
    (hlog : Tendsto (fun z ↦ u z - Real.log ‖z - p‖ • c) (𝓝[≠] p) (𝓝 b))
    (hΔ : LocallyIntegrableOn (Δ u) Ω) (φ : 𝓓(Ω, ℂ)) :
    ∫ z, Δ (φ : ℂ → ℂ) z • u z = (∫ z, φ z • Δ u z) + (2 * π * φ p) • c := by
  let φ₁ : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let φ₂ : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  have hφ (z : ℂ) : ContDiffAt ℝ 2 (φ : ℂ → ℂ) z := (φ.contDiff.of_le (by simp)).contDiffAt
  have hΔ₁ (z : ℂ) : Δ (φ₁ : ℂ → ℝ) z = (Δ (φ : ℂ → ℂ) z).re := by
    rw [TestFunction.postcompCLM_apply, (hφ z).laplacian_CLM_comp_left, Function.comp_apply,
      Complex.reCLM_apply]
  have hΔ₂ (z : ℂ) : Δ (φ₂ : ℂ → ℝ) z = (Δ (φ : ℂ → ℂ) z).im := by
    rw [TestFunction.postcompCLM_apply, (hφ z).laplacian_CLM_comp_left, Function.comp_apply,
      Complex.imCLM_apply]
  have hsplit (w : ℂ) (x : F) : w • x = w.re • x + Complex.I • (w.im • x) := by
    rw [smul_comm Complex.I w.im, Complex.re_smul_add_im_smul]
  have hloc := hu.continuousOn.locallyIntegrableOn_of_tendsto_sub_log hlog
  have h₁ := hu.integral_laplacian_smul_eq_add_of_tendsto_sub_log hlog hΔ φ₁
  have h₂ := hu.integral_laplacian_smul_eq_add_of_tendsto_sub_log hlog hΔ φ₂
  have hi₁ := φ₁.integrable_laplacian_smul (by simp) hloc
  have hi₂ := φ₂.integrable_laplacian_smul (by simp) hloc
  have hi₃ := φ₁.integrable_smul hΔ
  have hi₄ := φ₂.integrable_smul hΔ
  simp only [hΔ₁, hΔ₂] at h₁ h₂ hi₁ hi₂
  have hre (z : ℂ) : φ₁ z = (φ z).re := by simp [φ₁]
  have him (z : ℂ) : φ₂ z = (φ z).im := by simp [φ₂]
  simp only [hre, him] at h₁ h₂ hi₃ hi₄
  simp_rw [hsplit (Δ (φ : ℂ → ℂ) _), hsplit (φ _)]
  have hi₂' : Integrable fun z ↦ Complex.I • ((Δ (φ : ℂ → ℂ) z).im • u z) := hi₂.smul Complex.I
  have hi₄' : Integrable fun z ↦ Complex.I • ((φ z).im • Δ u z) := hi₄.smul Complex.I
  rw [integral_add hi₁ hi₂', integral_add hi₃ hi₄', integral_smul, integral_smul, h₁, h₂,
    hsplit (2 * π * φ p)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, smul_add]
  module

end TauCeti
