/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.ContMDiffMap
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic

/-!
# Chart compressions as operators on Schwartz functions

Let `c` be a chart of a manifold `M` modelled on `ℝⁿ` and let `φ`, `χ` be cutoffs with compact
supports in its target. The chart compression `u ↦ φ · P ((χ u) ∘ c) ∘ c⁻¹` of a complex-linear
operator `P` on the smooth functions on `M` sends Schwartz functions on `ℝⁿ` to Schwartz functions
(`OpenPartialHomeomorph.schwartzCompression`), linearly in `P`. Its values are those of
`OpenPartialHomeomorph.complexChartCompression`, and it only sees its input on the support of `χ`
(`OpenPartialHomeomorph.schwartzCompression_smulLeftCLM_of_eq_one`).

## Main definitions and results

* `OpenPartialHomeomorph.schwartzCompression`: the chart compression of an operator on `M` by two
  cutoffs, as an operator on the Schwartz functions on `ℝⁿ`, linear in the operator.
* `OpenPartialHomeomorph.schwartzCompression_smulLeftCLM_of_eq_one`: multiplying the input by a
  function equal to `1` on the support of the input cutoff does not change the compression.
-/

public section

open TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ))

/-- The chart compression `u ↦ φ · P ((χ u) ∘ c) ∘ c⁻¹` of an operator `P` on the smooth functions
on `M`, as an operator on the Schwartz functions on `ℝⁿ`, linear in `P`. -/
noncomputable def schwartzCompression :
    (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) →ₗ[ℂ]
      𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ) where
  toFun P := c.cutoffPushforwardSchwartz hc φ ∘ₗ P ∘ₗ c.complexCutoffPullback hc χ ∘ₗ
    SchwartzMap.toContMDiffMapₗ
  map_add' P Q := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' a P := by rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

variable (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)

/-- The chart compression of `P` is `P` between the pullback by `χ` and the pushforward by `φ`. -/
theorem schwartzCompression_def :
    c.schwartzCompression hc φ χ P = c.cutoffPushforwardSchwartz hc φ ∘ₗ P ∘ₗ
      c.complexCutoffPullback hc χ ∘ₗ SchwartzMap.toContMDiffMapₗ :=
  LinearMap.ext fun _ ↦ rfl

/-- The values of `OpenPartialHomeomorph.schwartzCompression` are those of the chart
compression. -/
@[simp]
theorem schwartzCompression_apply (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    c.schwartzCompression hc φ χ P u x =
      c.complexChartCompression hc φ χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  simp [schwartzCompression_def]

/-- **A chart compression only sees its input near the support of the input cutoff.** If `θ = 1`
on the support of `χ`, multiplying the input by `θ` does not change the compression. -/
theorem schwartzCompression_smulLeftCLM_of_eq_one {θ : 𝓢(CoordinateSpace n, ℂ)}
    (hθ : ∀ y ∈ tsupport χ, θ y = 1) (u : 𝓢(CoordinateSpace n, ℂ)) :
    c.schwartzCompression hc φ χ P (SchwartzMap.smulLeftCLM ℂ ⇑θ u) =
      c.schwartzCompression hc φ χ P u := by
  simp only [schwartzCompression_def, LinearMap.comp_apply, SchwartzMap.toContMDiffMapₗ_apply]
  congr 2
  ext q
  by_cases hq : q ∈ c.source
  · simp only [complexCutoffPullback_apply_of_mem hc _ _ hq, ContMDiffMap.coe_ofContDiff,
      SchwartzMap.smulLeftCLM_apply_apply θ.hasTemperateGrowth]
    by_cases hχq : χ (c q) = 0
    · simp [hχq]
    · rw [hθ _ (subset_tsupport _ hχq), one_smul]
  · simp [complexCutoffPullback_apply_of_notMem hc _ _ hq]

end OpenPartialHomeomorph
