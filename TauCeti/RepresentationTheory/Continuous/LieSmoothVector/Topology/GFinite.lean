/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.JointContinuity
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity

/-!
# `G`-finite vectors are dense in the smooth topology

Let `π` be a strongly continuous representation (every orbit `g ↦ π g v` is continuous) of a real
Lie group `G` on a Banach space `V` over `ℝ` or `ℂ`. A `G`-finite vector `v`, one whose orbit spans
a finite-dimensional subspace, is smooth (`Representation.IsGFinite.isLieSmoothVector`,
`ContRepresentation.gFiniteSubmodule_le_lieSmoothVectors`).

For a family `X` spanning the Lie algebra, the inclusion of `LieSmoothSpace I π X` into `V` is an
injective intertwining map, so a smooth vector is `G`-finite for the action on the smooth vectors
exactly when it is `G`-finite in `V`. When `G` is compact, `LieSmoothSpace I π X` is a complete
Hausdorff locally convex space on which `G` acts with continuous orbits, so its `G`-finite vectors
are dense by `ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`. Hence the
`G`-finite vectors of `V`, which all lie in the smooth vectors, are dense in the smooth topology.

## Main results

* `ContRepresentation.LieSmoothSpace.isGFinite_contRepresentation_iff`: `G`-finiteness in the
  smooth vectors agrees with `G`-finiteness in `V`.
* `ContRepresentation.LieSmoothSpace.dense_gFiniteSubmodule`,
  `ContRepresentation.LieSmoothSpace.dense_inclusion_preimage_gFiniteSubmodule`: for a compact
  Lie group, the `G`-finite vectors are dense in the smooth topology.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.5.
-/

public section

open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

namespace LieSmoothSpace

variable [T2Space G] [I.Boundaryless] {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

/-- A smooth vector is `G`-finite in `LieSmoothSpace I π X` exactly when it is `G`-finite in `V`:
the inclusion is an injective intertwining map. -/
theorem isGFinite_contRepresentation_iff (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (v : LieSmoothSpace I π X) :
    (contRepresentation I π X hX).toRepresentation.IsGFinite v ↔
      π.toRepresentation.IsGFinite (inclusion I π X v) := by
  let f := (inclusion I π X).toLinearMap.intertwiningMap_of_isIntertwiningMap
    (ρ := (contRepresentation I π X hX).toRepresentation) (σ := π.toRepresentation)
    fun g w ↦ by
      change inclusion I π X (contRepresentation I π X hX g w) = π g (inclusion I π X w)
      simp
  exact ⟨fun h ↦ h.map f, fun h ↦ .of_injective f inclusion_injective h⟩

variable [CompactSpace G] [CompleteSpace V]

/-- **The `G`-finite vectors are dense in the smooth topology.** For a strongly continuous
representation of a compact real Lie group on a Banach space and a family `X` spanning the Lie
algebra, the `G`-finite vectors of the Fréchet representation `LieSmoothSpace I π X` are dense:
`ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace` applies, since the smooth vectors
are complete, Hausdorff and locally convex, and the orbits of the action on them are continuous. -/
theorem dense_gFiniteSubmodule (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    Dense ((contRepresentation I π X hX).toRepresentation.gFiniteSubmodule :
      Set (LieSmoothSpace I π X)) := by
  have := completeSpace hπ hX
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact dense_gFiniteSubmodule_of_locallyConvexSpace _ (continuous_contRepresentation_apply hπ hX)

/-- **The `G`-finite vectors of `V` are dense in the smooth topology.** For a strongly continuous
representation of a compact real Lie group on a Banach space, the smooth vectors that are `G`-finite
in `V` are dense in `LieSmoothSpace I π X`; every `G`-finite vector of `V` is smooth
(`ContRepresentation.gFiniteSubmodule_le_lieSmoothVectors`). -/
theorem dense_inclusion_preimage_gFiniteSubmodule (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    Dense (inclusion I π X ⁻¹' π.toRepresentation.gFiniteSubmodule) := by
  convert dense_gFiniteSubmodule hπ hX using 1
  ext v
  simp [isGFinite_contRepresentation_iff hX]

end LieSmoothSpace

end ContRepresentation
