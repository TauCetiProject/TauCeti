/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Synge.FreeLoopTopology
public import TauCeti.Geometry.Manifold.Riemannian.Synge.SmoothLoopRepresentative

/-!
# A smooth noncontractible loop from non-simple-connectivity

Combining the fundamental-group construction with smooth approximation gives a smooth free loop
which is not freely homotopic to a constant loop.
-/

public section

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold.Synge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

theorem exists_smooth_noncontractible_loop_of_not_simplyConnected
    [PathConnectedSpace M] (h : ¬ SimplyConnectedSpace M) :
    ∃ γ : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ ∘ Circle.exp) ∧
      γ ∉ TauCeti.contractibleLoops M := by
  obtain ⟨γ₀, hγ₀⟩ := exists_noncontractible_loop_of_not_simplyConnected (X := M) h
  obtain ⟨γ₁, hγ₁, hjoined⟩ := exists_smooth_loop_joined (I := I) (M := M) γ₀
  refine ⟨γ₁, hγ₁, ?_⟩
  intro hmem
  apply hγ₀
  obtain ⟨q, hq⟩ := (TauCeti.mem_contractibleLoops_iff).1 hmem
  exact (TauCeti.mem_contractibleLoops_iff).2 ⟨q, hjoined.trans hq⟩

end TauCeti.Manifold.Synge
