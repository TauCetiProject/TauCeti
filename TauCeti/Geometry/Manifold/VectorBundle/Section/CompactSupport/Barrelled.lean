/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus

/-!
# Compactly supported sections form a barrelled space

Let `V` be a smooth vector bundle with Banach model fibre over a Hausdorff Lindelöf manifold `M`
modelled on a locally compact space, for instance a finite-rank bundle over a σ-compact manifold.
Its compactly supported `C^n` sections carry the test topology
`ContMDiffSection.compactlySupportedTopology`, the final locally convex topology of the
fixed-support stages `supportedIn I F n V K`, `K` compact, each with the compact derivative
topology. This file shows that the test topology is barrelled
(`ContMDiffSection.barrelledSpace_compactlySupportedTopology`).

A section supported in the closed set `K` is one that vanishes on `Kᶜ`, and the sections vanishing
on a set form a closed subspace (`ContMDiffSection.isClosed_vanishingOn`). The space of all
sections is completely metrizable (`ContMDiffSection.isCompletelyMetrizableSpace_frameTopology`),
so each stage is completely metrizable, a Fréchet space, and hence barrelled
(`BaireSpace.instBarrelledSpace`). A final locally convex topology of barrelled spaces is barrelled
(`TauCeti.FinalLocallyConvexTopology.barrelledSpace`).

Consequently the Banach–Steinhaus theorem (`PolynormableSpace.banach_steinhaus`) applies to
continuous linear maps out of the compactly supported sections, and separately continuous bilinear
maps on them are hypocontinuous (`LinearMap.continuous_of_barrelledSpace`).

## Main results

* `ContMDiffSection.barrelledSpace_compactlySupportedTopology`: the compactly supported sections
  with their test topology form a barrelled space.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 33 (barrelled spaces: Fréchet spaces and their inductive limits are barrelled).
* N. Bourbaki, *Topological Vector Spaces*, Chapter III, §4, no. 1, Corollary 3 to
  Proposition 2 (inductive limits of barrelled spaces are barrelled).
-/

public section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Compactly supported sections form a barrelled space.** Over a Hausdorff Lindelöf manifold
modelled on a locally compact space, the compactly supported `C^n` sections of a vector bundle with
Banach model fibre, for finite or smooth regularity `n`, are barrelled for the test topology of any
covering frame system. -/
theorem barrelledSpace_compactlySupportedTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := compactlySupportedTopology (I := I) (n := n) e U hU
    BarrelledSpace ℝ (compactlySupported I F n V) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  have := continuousSMul_frameTopology (I := I) (n := n) e U hU
  have := isCompletelyMetrizableSpace_frameTopology (I := I) (n := n) e U hU hcover
  -- Each fixed-support stage is the closed subspace of sections vanishing off its compact set.
  have (K : Compacts M) :
      BarrelledSpace ℝ (supportedIn I F n V K : Submodule ℝ Cₛ^n⟮I; F, V⟯) := by
    have hK : (supportedIn I F n V K : Set Cₛ^n⟮I; F, V⟯) = vanishingOn I F n V (K : Set M)ᶜ := by
      ext s
      simp [mem_vanishingOn, tsupport_subset_iff K.isCompact.isClosed]
    have : IsCompletelyMetrizableSpace (supportedIn I F n V K : Submodule ℝ Cₛ^n⟮I; F, V⟯) :=
      (hK ▸ isClosed_vanishingOn e U hU hcover _).isCompletelyMetrizableSpace
    infer_instance
  rw [compactlySupportedTopology_def]
  exact TauCeti.FinalLocallyConvexTopology.barrelledSpace _

end ContMDiffSection
