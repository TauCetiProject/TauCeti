/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Local contractibility of manifolds

Every point of a real or complex manifold, possibly with boundary or corners, has a basis of
contractible neighbourhoods. For any model with corners `I : ModelWithCorners 𝕜 E H` whose ambient
normed space `E` is also a real normed space, the model space `H` is homeomorphic to the `ℝ`-convex
set `range I`, hence strongly locally contractible
(`ModelWithCorners.stronglyLocallyContractibleSpace`), and a charted space inherits this property
from its model through the inverse charts (`ChartedSpace.stronglyLocallyContractibleSpace`). The
circle is an instance (`instStronglyLocallyContractibleSpaceCircle`).

In particular every point of a manifold has arbitrarily small open neighbourhoods whose inclusion
is nullhomotopic, which is what makes small neighbourhoods of finitely many points categorical in
the sense of Lusternik and Schnirelmann.
-/

public section

open Set Topology

/-- The model space of a model with corners whose ambient normed space is a real normed space
(in particular any real or complex model with corners) is strongly locally contractible. -/
theorem ModelWithCorners.stronglyLocallyContractibleSpace {𝕜 E H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) :
    StronglyLocallyContractibleSpace H :=
  have := I.convex_range.stronglyLocallyContractibleSpace
  I.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.stronglyLocallyContractibleSpace

/-- A charted space modelled on a strongly locally contractible space is strongly locally
contractible. -/
theorem ChartedSpace.stronglyLocallyContractibleSpace (H : Type*) [TopologicalSpace H]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [StronglyLocallyContractibleSpace H] :
    StronglyLocallyContractibleSpace M := by
  refine .of_bases
    (p := fun x s ↦ s ∈ 𝓝 (chartAt H x x) ∧ ContractibleSpace s ∧ s ⊆ (chartAt H x).target)
    (s := fun x s ↦ (chartAt H x).symm '' s) (fun x ↦ ?_) fun x s ⟨_, hs, hst⟩ ↦ ?_
  · rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
    exact (contractible_subset_basis (chartAt H x).open_target (mem_chart_target H x)).map _
  · exact ((chartAt H x).symm.homeomorphOfImageSubsetSource ((chartAt H x).symm_source ▸ hst)
      rfl).contractibleSpace_iff.mp hs

/-- The circle is strongly locally contractible, as a manifold modelled on
`EuclideanSpace ℝ (Fin 1)`. -/
instance instStronglyLocallyContractibleSpaceCircle : StronglyLocallyContractibleSpace Circle :=
  ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 1)) Circle
