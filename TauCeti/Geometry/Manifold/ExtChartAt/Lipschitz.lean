/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Transporting Lipschitz bounds through extended charts

A map that is Lipschitz in one extended chart remains locally Lipschitz after composition
with a function that is `C¹` in those coordinates. In particular this applies to a change
of charts, even at corners, since the model has convex range.
-/

public section

open Filter Set
open scoped NNReal Topology

/-- If `γ` is Lipschitz near `t` in an extended chart and `f` is `C¹` in that chart at `γ t`,
then `f ∘ γ` is Lipschitz on a neighborhood of `t` relative to `s`. -/
theorem LipschitzOnWith.exists_lipschitzOnWith_comp_of_extend
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
    {e : OpenPartialHomeomorph M H} {X : Type*} [PseudoEMetricSpace X]
    {γ : X → M} {f : M → F} {s U : Set X} {t : X} {K : ℝ≥0}
    (hK : LipschitzOnWith K (e.extend I ∘ γ) U) (ht : t ∈ s) (hU : U ∈ 𝓝[s] t)
    (hmaps : MapsTo γ U (e.extend I).source)
    (hf : ContDiffWithinAt ℝ 1 (f ∘ (e.extend I).symm) (range I) (e.extend I (γ t))) :
    ∃ L, ∃ V ∈ 𝓝[s] t, LipschitzOnWith L (f ∘ γ) V := by
  obtain ⟨L, W, hW, hL⟩ := hf.exists_lipschitzOnWith I.convex_range
  have hcont : ContinuousWithinAt (e.extend I ∘ γ) s t :=
    (hK.continuousOn t (mem_of_mem_nhdsWithin ht hU)).mono_of_mem_nhdsWithin hU
  have hrange : Tendsto (e.extend I ∘ γ) (𝓝[s] t) (𝓝[range I] (e.extend I (γ t))) :=
    tendsto_nhdsWithin_iff.2 ⟨hcont, .of_forall fun r ↦ ⟨e (γ r), rfl⟩⟩
  refine ⟨L * K, U ∩ (e.extend I ∘ γ) ⁻¹' W, inter_mem hU (hrange hW),
    (hL.comp (hK.mono inter_subset_left) fun _ hr ↦ hr.2).congr fun r hr ↦ ?_⟩
  simp only [Function.comp_apply, (e.extend I).left_inv (hmaps hr.1)]
