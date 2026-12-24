/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.SmoothApprox.Basic
public import TauCeti.Geometry.Manifold.Topology

/-!
# Smooth noncontractible free loops

On a connected finite-dimensional Hausdorff manifold without boundary that is not simply connected,
there is a smooth free loop which is not freely homotopic to a constant loop. The loop is obtained
by first applying the fundamental-group criterion for a noncontractible loop
(`TauCeti.exists_noncontractible_loop_of_not_simplyConnectedSpace`) and then replacing it by a
homotopic smooth loop by Whitney approximation
(`ContinuousMap.exists_contMDiff_homotopic_of_isCompact_closure_range`).
-/

public section

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold

/-- On a connected finite-dimensional Hausdorff manifold without boundary that is not simply
connected, there is a smooth free loop not freely homotopic to a constant loop. -/
theorem exists_smooth_noncontractible_loop_of_not_simplyConnectedSpace
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [ConnectedSpace M] (h : ¬ SimplyConnectedSpace M) :
    ∃ γ : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ ∘ Circle.exp) ∧
      γ ∉ TauCeti.contractibleLoops M := by
  have : PathConnectedSpace M := I.pathConnectedSpace M
  obtain ⟨γ₀, hγ₀⟩ :=
    TauCeti.exists_noncontractible_loop_of_not_simplyConnectedSpace (X := M) h
  obtain ⟨γ₁, hγ₁, hhom⟩ :=
    γ₀.exists_contMDiff_homotopic_of_isCompact_closure_range (I := 𝓡 1) (J := I) ⊤
      (isCompact_range γ₀.continuous).closure
  have hγ₁' : ContMDiff 𝓘(ℝ) I ∞ (γ₁ ∘ Circle.exp) :=
    (TauCeti.contMDiff_circle_iff_comp_circleExp (I := I) (n := ∞)).mp hγ₁
  refine ⟨γ₁, hγ₁', ?_⟩
  intro hmem
  exact hγ₀ (TauCeti.pathComponent_subset_contractibleLoops hmem
    (mem_pathComponent_iff.mpr (ContinuousMap.homotopic_iff_joined.mp hhom).symm))

end TauCeti.Manifold
