/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Geometry.Manifold.Measure.CutoffPullback

/-!
# Pairing chart readings with Schwartz functions against a smooth positive density

Let `M` be a manifold modelled on `ℝⁿ`, `μ` a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), `e` a chart of the maximal smooth atlas and `ψ` a cutoff on
its target. For a smooth function `u` on `M`, `ψ · (u ∘ e⁻¹)` is its reading in the chart, a
Schwartz function on `ℝⁿ` (`OpenPartialHomeomorph.cutoffPushforwardSchwartz`).

This file shows that pairing a Schwartz function `b` with these readings is pairing `u` with a
fixed smooth function `w` on `M`
(`TauCeti.exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz`):

`∫ ⟪w, u⟫ dμ = ∫ ⟪b, ψ · (u ∘ e⁻¹)⟫ dy`.

Here `w = (θ b) ∘ e`, extended by `0`, where `ρ θ = ψ` for the density `ρ` of `μ` in the chart. In
the other direction, for a cutoff `θ` on the chart target, pairing the pullbacks `(θ f) ∘ e` of
smooth functions `f` on `ℝⁿ` with `u` is pairing `f` with a reading of `u`
(`TauCeti.exists_forall_integral_inner_complexCutoffPullback_eq`). No Sobolev space appears: the
statements are used to identify the `L²` pairings of chart readings with operators and functionals
on smooth functions on `M`.
-/

public section

open Set MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [MeasurableSpace M] {μ : Measure M} {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- **The pullback of a function on the chart.** Let `ρ` be the density of `μ` in the chart `e`,
and `θ` a cutoff with `ρ θ = ψ` on the chart target. Pairing the smooth function `(θ f) ∘ e` on
`M` with `u` is pairing `f` with the reading `ψ · (u ∘ e⁻¹)` of `u` on `ℝⁿ`. -/
private theorem integral_inner_complexCutoffPullback_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {ρ : CoordinateSpace n → ℝ}
    (hint : ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
      ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hθ : ∀ y ∈ e.target, ρ y * θ y = ψ y) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n;
      𝓘(ℝ, ℂ), ℂ⟯) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, ⟪e.complexCutoffPullback he θ f x, u x⟫_ℂ ∂μ =
      ∫ y, ⟪f y, e.cutoffPushforwardSchwartz he ψ u y⟫_ℂ := by
  rw [integral_inner_complexCutoffPullback_left he hint θ f u.contMDiff.continuous]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ e.target
  · simp only [cutoffPushforwardSchwartz_apply, ← hθ y hy, RCLike.inner_apply,
      Complex.real_smul]
    push_cast
    ring
  · -- Off the chart target both cutoffs vanish.
    have h0 (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : φ y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ.tsupport_subset h)
    simp [cutoffPushforwardSchwartz_apply, h0 θ, h0 ψ]

/-- **Pairing with pullbacks from a chart.** Let `μ` have a smooth positive density and `θ` be a
cutoff in a chart `e`. There is a cutoff `ψ` in the same chart such that pairing the pullback
`(θ f) ∘ e` of a smooth function `f` on `ℝⁿ` with a smooth function `u` on `M` is pairing `f` with
the reading `ψ · (u ∘ e⁻¹)` of `u`: `∫ ⟪(θ f) ∘ e, u⟫ dμ = ∫ ⟪f, ψ · (u ∘ e⁻¹)⟫ dy`. Here `ψ = ρ θ`
for the density `ρ` of `μ` in the chart. -/
theorem exists_forall_integral_inner_complexCutoffPullback_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
      ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯)
        (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        ∫ x, ⟪e.complexCutoffPullback he θ f x, u x⟫_ℂ ∂μ =
          ∫ y, ⟪f y, e.cutoffPushforwardSchwartz he ψ u y⟫_ℂ := by
  obtain ⟨ρ, hρ, -, hint⟩ := hasSmoothPositiveDensity_iff.1 hμ e he
  exact ⟨TestFunction.smulLeftCLMOfContDiffOn hρ θ,
    integral_inner_complexCutoffPullback_eq he hint _ θ fun y _ ↦ by
      simp [TestFunction.smulLeftCLMOfContDiffOn_apply]⟩

/-- **Schwartz functions in a chart as smooth functions on `M`.** Let `μ` have a smooth positive
density and `ψ` be a cutoff in a chart `e`. For every Schwartz function `b` on `ℝⁿ` there is a
smooth function `w` on `M` such that pairing `w` with a smooth function `u` on `M` is pairing `b`
with the reading `ψ · (u ∘ e⁻¹)` of `u`: `∫ ⟪w, u⟫ dμ = ∫ ⟪b, ψ · (u ∘ e⁻¹)⟫ dy`. Here
`w = (θ b) ∘ e`, extended by `0`, where `ρ θ = ψ` for the density `ρ` of `μ` in the chart. -/
theorem exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (b : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ w : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ∫ x, ⟪w x, u x⟫_ℂ ∂μ = ∫ y, ⟪b y, e.cutoffPushforwardSchwartz he ψ u y⟫_ℂ := by
  obtain ⟨ρ, hρ, hρpos, hint⟩ := hasSmoothPositiveDensity_iff.1 hμ e he
  set θ := TestFunction.smulLeftCLMOfContDiffOn (hρ.inv fun y hy ↦ (hρpos y hy).ne') ψ
  have hθ (y : CoordinateSpace n) (hy : y ∈ e.target) : ρ y * θ y = ψ y := by
    simp [θ, TestFunction.smulLeftCLMOfContDiffOn_apply, ← mul_assoc,
      mul_inv_cancel₀ (hρpos y hy).ne']
  refine ⟨e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff b (b.smooth ⊤)), fun u ↦ ?_⟩
  rw [integral_inner_complexCutoffPullback_eq he hint ψ θ hθ, ContMDiffMap.coe_ofContDiff]

end TauCeti
