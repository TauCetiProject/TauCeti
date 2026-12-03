/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.UnitSection
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Smooth
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Crossing.Period
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Separation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Topology

/-!
# Separation by compact two-sided hypersurfaces

If the complement of a compact connected two-sided hypersurface were connected, a loop could
cross its normal collar and return without another crossing. The period on that loop contradicts
the vanishing of the first de Rham cohomology of the ambient manifold.
-/

public section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- A compact connected hypersurface with a chosen smooth unit normal separates when the first
de Rham cohomology vanishes. The two components contain the respective signed normal-exponential
sides, and each closes up by adjoining the hypersurface. -/
theorem separates_of_subsingleton_deRhamCohomology_one [CompactSpace M] [ConnectedSpace M]
    [PreconnectedSpace N] (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (ν : (x : M) → TangentSpace J (f x))
    (hνcont : ContMDiff I J.tangent ∞ (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)))
    (hνunit : ∀ x, ‖ν x‖ = 1 ∧ ν x ∈ orthogonalNormalSpace I J f x)
    (hH : Subsingleton (deRhamCohomology J N 1)) :
    ∃ ε > 0, ∃ c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞,
      c.source = univ ×ˢ Ioo (-ε) ε ∧ (∀ x, c (x, 0) = f x) ∧
      (∀ p ∈ c.source, c p = Manifold.riemannianExp J N (f p.1) (p.2 • ν p.1)) ∧
      ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
        A ∪ B = (range f)ᶜ ∧
        NormalCollar.sidePos c.toOpenPartialHomeomorph ε ⊆ A ∧
        NormalCollar.sideNeg c.toOpenPartialHomeomorph ε ⊆ B ∧
        closure A = A ∪ range f ∧ closure B = B ∪ range f := by
  have hline : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E := by
    rw [hdim, Nat.add_sub_cancel_left, Module.finrank_self]
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hline
  let := f.normalSpaceVectorBundle hn hline
  obtain ⟨u, hu, hu1, huν⟩ := f.exists_intrinsicUnitSection hline ν hνcont hνunit
  obtain ⟨ε, hε, c, hc, he, hc0⟩ :=
    f.exists_partialDiffeomorph_normalCollar hline (Module.finrank_self ℝ) u hu hu1
  have hclosed : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  have : LocallyPathConnectedSpace G := J.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace G N
  have hs := c.toOpenPartialHomeomorph_source.trans hc
  have hc0' (x : M) : c.toOpenPartialHomeomorph (x, 0) = f x :=
    (congrFun c.toFun'_toOpenPartialHomeomorph _).trans (hc0 x)
  refine ⟨ε, hε, c, hc, hc0, ?_, ?_⟩
  · intro p hp
    rw [he p hp, f.normalExp_apply, map_smul, huν]
  · apply NormalCollar.exists_components_of_not_isPreconnected_compl hs hε hc0' hclosed
    intro h
    let x : M := Classical.arbitrary M
    let r := ε / 2
    have hr : 0 < r := half_pos hε
    have hre : r < ε := half_lt_self hε
    have hp : c (x, r) ∉ range f := by
      rw [← congrFun c.toFun'_toOpenPartialHomeomorph]
      refine (NormalCollar.disjoint_range_sidePos hs hc0').subset_compl_left ?_
      rw [NormalCollar.sidePos_def]
      exact mem_image_of_mem _ ⟨mem_univ _, hr, hre⟩
    have hm : c (x, -r) ∉ range f := by
      rw [← congrFun c.toFun'_toOpenPartialHomeomorph]
      refine (NormalCollar.disjoint_range_sideNeg hs hc0').subset_compl_left ?_
      rw [NormalCollar.sideNeg_def]
      exact mem_image_of_mem _ ⟨mem_univ _, neg_lt_neg hre, neg_neg_of_pos hr⟩
    have hpath := (hclosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨_, hp⟩, h⟩
    exact NormalCollar.not_joinedIn_compl_of_subsingleton_deRhamCohomology_one hs hc0' hr hre x hH
      (hpath.joinedIn _ hp _ hm)

end SmoothEmbedding

end TauCeti
