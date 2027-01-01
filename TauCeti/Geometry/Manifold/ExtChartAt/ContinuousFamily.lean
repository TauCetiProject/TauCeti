/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Continuous families of points found in an extended chart

The implicit function theorem, applied in the extended chart of a manifold `M` at a point `x`,
solves a condition `Q p z` on `z : M` depending on a parameter `p` by a point `ζ p` of the model
vector space, unique near the image of `x`. On a boundaryless manifold the points `φ⁻¹ (ζ p)`, for
`φ` the extended chart at `x`, are then solutions in `M`, unique near `x` and continuous in `p`
(`TauCeti.exists_continuousOn_forall_iff_eq_of_extChartAt`). Only the continuity of the chart and
of its inverse is used.
-/

public section

open Function Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M]

/-- **Carrying a continuous family of unique solutions from a chart to the manifold.** Let `Q p z`
be a condition on points `z` of a boundaryless manifold depending on a parameter `p`. Suppose that
for `p` in a neighbourhood `U` of `p₀` within `A` the condition, read in the extended chart at `x`,
has in a fixed neighbourhood `O` of the image of `x` exactly one solution `ζ p`, continuous in `p`
and equal to the image of `x` for `p = p₀`. Then for `p` near `p₀` within `A` the condition has
exactly one solution in a fixed neighbourhood of `x`, continuous in `p` and equal to `x` for
`p = p₀`. -/
theorem exists_continuousOn_forall_iff_eq_of_extChartAt {P : Type*} [TopologicalSpace P] {A : Set P}
    {p₀ : P} (hp₀ : p₀ ∈ A) {x : M} {Q : P → M → Prop} {ζ : P → E} {U : Set P} (hU : U ∈ 𝓝[A] p₀)
    {O : Set E} (hO : O ∈ 𝓝 (extChartAt I x x)) (hζ₀ : ζ p₀ = extChartAt I x x)
    (hζc : ContinuousOn ζ U)
    (hζ : ∀ p ∈ U, ζ p ∈ O ∧ ∀ z ∈ O, Q p ((extChartAt I x).symm z) ↔ z = ζ p) :
    ∃ ζ' : P → M, ∃ U' ∈ 𝓝[A] p₀, ∃ O' ∈ 𝓝 x, ζ' p₀ = x ∧ ContinuousOn ζ' U' ∧
      ∀ p ∈ U', ζ' p ∈ O' ∧ ∀ z ∈ O', Q p z ↔ z = ζ' p := by
  set φ := extChartAt I x
  have hUt : U ∩ ζ ⁻¹' φ.target ∈ 𝓝[A] p₀ :=
    Filter.inter_mem hU (((hζc p₀ (mem_of_mem_nhdsWithin hp₀ hU)).mono_of_mem_nhdsWithin
      hU).preimage_mem_nhdsWithin (hζ₀ ▸ extChartAt_target_mem_nhds x))
  refine ⟨φ.symm ∘ ζ, _, hUt, φ.source ∩ φ ⁻¹' O, Filter.inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds hO),
    by rw [comp_apply, hζ₀]; exact extChartAt_to_inv x,
    (continuousOn_extChartAt_symm x).comp (hζc.mono inter_subset_left) fun p hp ↦ hp.2,
    fun p ⟨hpU, hpt⟩ ↦ ⟨⟨φ.map_target hpt, ?_⟩, fun z ⟨hz, hzO⟩ ↦ ?_⟩⟩
  · rw [mem_preimage, comp_apply, φ.right_inv hpt]
    exact (hζ p hpU).1
  · have h := (hζ p hpU).2 (φ z) hzO
    rw [φ.left_inv hz] at h
    rw [h, comp_apply, φ.eq_symm_apply hz hpt]

end TauCeti
