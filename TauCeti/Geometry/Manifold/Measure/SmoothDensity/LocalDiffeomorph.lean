/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Parametrization

/-!
# Pushing forward test functions along a local diffeomorphism

Let `M` be a manifold modelled on `E`, `μ` a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) and `Θ : E → M` a local diffeomorphism at `x₀`. For a smooth
function `φ` supported near `x₀`, the image under `Θ` of the measure `φ(t) dt` is `a μ` for a smooth
function `a` on `M` with compact support
(`TauCeti.HasSmoothPositiveDensity.exists_forall_integral_mul_eq_of_isLocalDiffeomorphAt`):

`∫ a f dμ = ∫ φ(t) f(Θ t) dt`.

In the chart `Θ⁻¹`, in which `μ` has density `ρ`, the function `a` is `φ / ρ`.
-/

public section

open MeasureTheory Set Topology
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [OpensMeasurableSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [MeasurableSpace M]

/-- **Pushing forward test functions along a local diffeomorphism.** Let `μ` have a smooth positive
density and let `Θ : E → M` be a local diffeomorphism at `x₀`. There is a neighbourhood `W` of `x₀`
such that for every smooth `φ` with compact support in `W` the image of `φ(t) dt` under `Θ` is `a μ`
for a smooth function `a`, whose support is compact and lies in the image of that of `φ`. -/
theorem HasSmoothPositiveDensity.exists_forall_integral_mul_eq_of_isLocalDiffeomorphAt
    {μ : Measure M} (hμ : HasSmoothPositiveDensity E μ) {Θ : E → M} {x₀ : E}
    (hΘ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Θ x₀) :
    ∃ W ∈ 𝓝 x₀, ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∃ a : M → ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ a ∧ HasCompactSupport a ∧
        tsupport a ⊆ Θ '' tsupport φ ∧
        ∀ f : M → ℂ, Continuous f → ∫ x, a x * f x ∂μ = ∫ t, φ t * f (Θ t) := by
  obtain ⟨e, he, hx₀, heΘ⟩ := hΘ.exists_mem_maximalAtlas_eqOn_symm
  obtain ⟨ρ, hρ, hρ0, hint⟩ := hasSmoothPositiveDensity_iff.1 hμ e he
  refine ⟨e.target, e.open_target.mem_nhds hx₀, fun φ hφ hφc hφs ↦ ?_⟩
  -- In the chart, `a` is `θ = φ / ρ`.
  let θ : 𝓓(⟨e.target, e.open_target⟩, ℂ) :=
    TestFunction.smulLeftCLMOfContDiffOn (hρ.inv fun y hy ↦ (hρ0 y hy).ne') ⟨φ, hφ, hφc, hφs⟩
  have hθ (y : E) : θ y = ((ρ y)⁻¹ : ℝ) • φ y := by
    simp [θ, TestFunction.smulLeftCLMOfContDiffOn_apply]
  have hθφ : tsupport θ ⊆ tsupport φ :=
    (TestFunction.tsupport_smulLeftCLMOfContDiffOn_subset _ _).trans inter_subset_right
  have hθe : tsupport θ ⊆ (e.extend 𝓘(ℝ, E)).target := by simpa using θ.tsupport_subset
  have hs := e.tsupport_indicator_comp_extend_subset (I := 𝓘(ℝ, E)) θ.hasCompactSupport hθe
  have hsΘ : tsupport (e.source.indicator (θ ∘ e.extend 𝓘(ℝ, E))) ⊆ Θ '' tsupport φ :=
    hs.trans (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hθφ hy, (heΘ (θ.tsupport_subset hy)).symm⟩)
  have hse : tsupport (e.source.indicator (θ ∘ e.extend 𝓘(ℝ, E))) ⊆ e.source :=
    hs.trans (by
      rintro _ ⟨y, hy, rfl⟩
      exact e.map_target (θ.tsupport_subset hy))
  have hac : HasCompactSupport (e.source.indicator (θ ∘ e.extend 𝓘(ℝ, E))) :=
    (θ.hasCompactSupport.isCompact.image_of_continuousOn
      ((e.continuousOn_extend_symm).mono hθe)).of_isClosed_subset (isClosed_tsupport _) hs
  have ha := OpenPartialHomeomorph.contMDiff_indicator_comp_extend he θ.contDiff
    θ.hasCompactSupport hθe
  refine ⟨_, ha, hac, hsΘ, fun f hf ↦ ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)
    (f := fun t ↦ φ t * f (Θ t)) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hφs h), zero_mul]]
  refine (hint _ (ha.continuous.mul hf) hac.mul_right (tsupport_mul_subset_left.trans hse)).trans
    (setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ ?_)
  have hρy : (ρ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ0 y hy).ne'
  simp [← heΘ hy, indicator_of_mem (e.map_target hy), e.right_inv hy, hθ, hρy, ← mul_assoc]

end TauCeti
