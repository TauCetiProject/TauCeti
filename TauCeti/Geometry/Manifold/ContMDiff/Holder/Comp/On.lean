/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Analysis.Holder.FaaDiBruno
import TauCeti.Geometry.Manifold.ExtChartAt.WrittenInModelSpace

/-!
# Composition with Hölder jets on a closed domain

A map into a real normed space can run along the boundary of the domain of an outer function.
For positive order and exponent at most one, local Hölder control of the highest derivative
*within* a uniquely differentiable domain containing the image suffices for Hölder regularity
of the composition. This includes the restriction of a Hölder jet on a closed ball to its
boundary sphere.
-/

public section

open Filter Function Metric Set
open scoped Manifold NNReal Topology

namespace TauCeti

variable {E F G H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {i : M → F} {g : F → G} {T : Set F} {k : ℕ} {α : ℝ≥0}

/-- For `1 ≤ k` and `α ≤ 1`, composing a `C^{k,α}` map with values in a uniquely
differentiable set `T` with a `C^k` function on `T` preserves `C^{k,α}` regularity if its
`k`th derivative within `T` is locally `α`-Hölder near each image point. This includes
points sent to the frontier of `T`. -/
theorem _root_.ContDiffOn.comp_contMDiffHolder_of_holderOnWith (hg : ContDiffOn ℝ k g T)
    (hi : ContMDiffHolder I 𝓘(ℝ, F) k α i) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hT : UniqueDiffOn ℝ T) (hiT : ∀ x, i x ∈ T)
    (hH : ∀ x, ∃ V ∈ 𝓝[T] (i x), ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ k g T) V) :
    ContMDiffHolder I 𝓘(ℝ, G) k α (g ∘ i) := by
  refine contMDiffHolder_iff.2 fun x ↦ ?_
  obtain ⟨V, hV, C, hH⟩ := hH x
  obtain ⟨-, r, hr, L, hdom, hd, hL⟩ :=
    contMDiffHolderAt_iff.1 (contMDiffHolder_iff.1 hi x)
  rw [writtenInExtChartAt_modelWithCornersSelf] at hd hL
  let z := extChartAt I x x
  let S := range I ∩ ball z r
  let j := i ∘ (extChartAt I x).symm
  have hz : z ∈ S := ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), mem_ball_self hr⟩
  have hj : MapsTo j S T := fun y _ ↦ hiT _
  obtain ⟨ρ, hρ, K, hK⟩ := exists_holderOnWith_iteratedFDerivWithin_comp_of_convex hk hα
    (I.convex_range.inter (convex_ball _ _)) hz (I.uniqueDiffOn.inter isOpen_ball) hT hd hg hj
    self_mem_nhdsWithin (by simpa [j, z] using hV) hL hH
  have hc : Continuous (g ∘ i) := hg.continuousOn.comp_continuous hi.contMDiff.continuous hiT
  apply contMDiffHolderAt_of_holderOnWith_inter_ball hc.continuousAt hr hρ
  · exact fun y hy ↦ ⟨(hdom hy).1, by simp⟩
  · rw [writtenInExtChartAt_modelWithCornersSelf]
    exact hg.comp hd hj
  · rw [writtenInExtChartAt_modelWithCornersSelf]
    exact hK

end TauCeti
