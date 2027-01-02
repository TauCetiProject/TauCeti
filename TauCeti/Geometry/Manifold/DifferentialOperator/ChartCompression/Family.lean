/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.SupportedIn
import TauCeti.Analysis.Distribution.TestFunction.WeakWhitney
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily

/-!
# Chart readings of smooth families of functions are continuous in the Schwartz space

Let `M` be a manifold modelled on `ℝⁿ`, `e` a chart of `M` and `ψ` a cutoff in the target of `e`.
A function `g` on `M` is read in `e` as the Schwartz function `ψ · (g ∘ e⁻¹)`
(`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). This file shows that the readings of a family
`g p` of functions, jointly smooth in a parameter `p` of a manifold and the point of `M`, depend
continuously on `p` in the topology of `𝓢(ℝⁿ, ℂ)`
(`OpenPartialHomeomorph.continuous_cutoffPushforwardSchwartz_of_contMDiff`).

The readings are supported in the fixed compact set `supp ψ`, where the topology of the Schwartz
space is that of uniform convergence of every derivative, and a jointly smooth family is
continuous for this topology.
-/

public section

open TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J ∞ P]

/-- **Readings of smooth families are continuous in the Schwartz space.** Let `g p` be
complex-valued smooth functions on `M`, depending on a parameter `p` of a manifold, jointly smooth
in `p` and the point of `M`. For a cutoff `ψ` in a chart `e`, the Schwartz functions
`ψ · (g p ∘ e⁻¹)` depend continuously on `p`. -/
theorem continuous_cutoffPushforwardSchwartz_of_contMDiff
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun q : P × M ↦ g q.1 q.2) :
    Continuous fun p ↦ e.cutoffPushforwardSchwartz he ψ (g p) := by
  let K : TopologicalSpace.Compacts (CoordinateSpace n) :=
    ⟨tsupport ψ, ψ.hasCompactSupport.isCompact⟩
  -- The readings as test functions supported in `K = supp ψ`.
  let f (p : P) : 𝓓_{K}(CoordinateSpace n, ℂ) :=
    .of_support_subset ((e.cutoffPushforwardSchwartz he ψ (g p)).smooth ⊤)
      (support_cutoffPushforwardSchwartz_subset he ψ (g p))
  have hf : Continuous f := by
    have h := ContMDiff.continuous_manifoldWeakWhitney (f := fun p ↦ (f p).toContMDiffMap)
      ((contMDiff_cutoffPushforwardSchwartz_of_contMDiff he (ψ := ψ) hg).congr fun q ↦ by simp [f])
    rw [ContMDiffMap.manifoldWeakWhitneyTopology_self] at h
    exact ContDiffMapSupportedIn.continuous_iff_continuous_toContMDiffMap.2 h
  exact ((ContDiffMapSupportedIn.toSchwartzMapCLM ℂ).continuous.comp hf).congr fun p ↦
    SchwartzMap.ext fun y ↦ ContDiffMapSupportedIn.toSchwartzMapCLM_apply ℂ (f p) y

end OpenPartialHomeomorph
