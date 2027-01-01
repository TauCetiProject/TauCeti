/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.FreeLoop
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
public import TauCeti.Topology.MappingSpace.NeighborhoodRetract
import TauCeti.Topology.Connected.LocallyPathConnected

/-!
# Mapping spaces into manifolds are locally path-connected and semilocally simply connected

Let `M` be a Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real normed
space, and let `K` be a compact space. The mapping space `C(K, M)`, with the compact-open
topology, is locally path-connected (`ContinuousMap.locallyPathConnectedSpace_of_isManifold`) and
semilocally simply connected (`ContinuousMap.semilocallySimplyConnectedSpace_of_isManifold`). No
compactness, second countability or paracompactness is assumed of `M`.

The image of a map `f : K → M` is compact, so it has an open neighbourhood `W` with a smooth map
into a Euclidean space and a retraction onto `W` of an open neighbourhood of the image of `W`
(`IsCompact.exists_euclidean_retraction`, from a Euclidean embedding of `W` and a tubular
neighbourhood of its image). So `W` is a neighbourhood retract of a Euclidean space, and
`C(K, W)` has both properties by `TauCeti.Topology.MappingSpace.NeighborhoodRetract`. Since `K` is
compact, `C(K, W)` is an open neighbourhood of `f` in `C(K, M)`
(`ContinuousMap.isOpenEmbedding_postcomp`), and both properties are local.

For `K` the circle this applies to the free loop space `𝓛M = C(S¹, M)`. Its subspace `𝓛₀M` of
contractible loops is a union of path components, hence open, and it inherits both properties
(`TauCeti.locallyPathConnectedSpace_contractibleLoops`,
`TauCeti.semilocallySimplyConnectedSpace_contractibleLoops`, for any space in place of `M`;
`TauCeti.locallyPathConnectedSpace_contractibleLoops_of_isManifold`,
`TauCeti.semilocallySimplyConnectedSpace_contractibleLoops_of_isManifold`). These are the
hypotheses under which the connected covering spaces of each path component of `𝓛₀M`, such as
the covering by capped loops of Hamiltonian Floer theory, are classified by subgroups of its
fundamental group.

## Main results

* `ContinuousMap.locallyPathConnectedSpace_of_isManifold`: `C(K, M)` is locally path-connected.
* `ContinuousMap.semilocallySimplyConnectedSpace_of_isManifold`: `C(K, M)` is semilocally simply
  connected.
* `TauCeti.locallyPathConnectedSpace_contractibleLoops_of_isManifold`,
  `TauCeti.semilocallySimplyConnectedSpace_contractibleLoops_of_isManifold`: the same for the
  contractible free loops `𝓛₀M`.

## References

* R. S. Palais, *Homotopy theory of infinite dimensional manifolds*, Topology 5 (1966), 1–16.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, for the covering of `𝓛₀M` by capped loops.
-/

public section

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {K M E H : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ContinuousMap

include I in
/-- Every map from a nonempty compact space into a manifold has a neighbourhood in `C(K, M)` that
is locally path-connected and semilocally simply connected. The map takes values in an open subset
`W` that is a neighbourhood retract of a Euclidean space, and the image of `C(K, W)` is an open
neighbourhood of the map in `C(K, M)`. -/
private theorem exists_mem_nhds_locallyPathConnectedSpace_semilocallySimplyConnectedSpace
    [Nonempty K] (f : C(K, M)) :
    ∃ U ∈ 𝓝 f, LocallyPathConnectedSpace U ∧ TauCeti.SemilocallySimplyConnectedSpace U := by
  obtain ⟨W, hW, hfW, n, Φ, hΦ, O, hO, hΦO, R, hR, hRW, hRΦ⟩ :=
    (isCompact_range f.continuous).exists_euclidean_retraction (I := I) (range_nonempty f)
  have hf (k : K) : f k ∈ W := hfW (mem_range_self k)
  have hi : Continuous (W.domRestrict Φ) := hΦ.continuous.comp continuous_subtypeVal
  have hiO (x : W) : W.domRestrict Φ x ∈ O := hΦO (mem_image_of_mem Φ x.property)
  let r (y : EuclideanSpace ℝ (Fin n)) : W := ⟨R y, hRW y⟩
  have hr : ContinuousOn r O := IsInducing.subtypeVal.continuousOn_iff.2 hR.continuousOn
  have hri : LeftInverse r (W.domRestrict Φ) := fun x ↦ Subtype.ext (hRΦ x x.property)
  have := locallyPathConnectedSpace_of_leftInverse K hi hO hiO hr hri
  have := semilocallySimplyConnectedSpace_of_leftInverse K hi hO hiO hr hri
  have he := isOpenEmbedding_postcomp (X := K) ⟨_, continuous_subtypeVal⟩
    hW.isOpenEmbedding_subtypeVal
  let h := he.isEmbedding.toHomeomorph
  exact ⟨_, he.isOpen_range.mem_nhds (by
    rw [range_postcomp _ IsInducing.subtypeVal]; exact fun k ↦ ⟨⟨f k, hf k⟩, rfl⟩),
    h.locallyPathConnectedSpace,
    LeftInverse.semilocallySimplyConnectedSpace h.apply_symm_apply h.continuous h.symm.continuous⟩

include I in
variable (K M) in
/-- **Mapping spaces into a manifold are locally path-connected.** For a compact space `K` and a
Hausdorff boundaryless smooth manifold `M` modelled on a finite-dimensional real normed space,
the mapping space `C(K, M)` with the compact-open topology is locally path-connected. -/
theorem locallyPathConnectedSpace_of_isManifold : LocallyPathConnectedSpace C(K, M) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · infer_instance
  refine .of_forall_exists_mem_nhds fun f ↦ ?_
  obtain ⟨U, hU, hUl, -⟩ :=
    exists_mem_nhds_locallyPathConnectedSpace_semilocallySimplyConnectedSpace I f
  exact ⟨U, hU, hUl⟩

include I in
variable (K M) in
/-- **Mapping spaces into a manifold are semilocally simply connected.** For a compact space `K`
and a Hausdorff boundaryless smooth manifold `M` modelled on a finite-dimensional real normed
space, the mapping space `C(K, M)` with the compact-open topology is semilocally simply
connected. -/
theorem semilocallySimplyConnectedSpace_of_isManifold :
    TauCeti.SemilocallySimplyConnectedSpace C(K, M) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · infer_instance
  refine .of_forall_exists_mem_nhds fun f ↦ ?_
  obtain ⟨U, hU, -, hUs⟩ :=
    exists_mem_nhds_locallyPathConnectedSpace_semilocallySimplyConnectedSpace I f
  exact ⟨U, hU, hUs⟩

end ContinuousMap

namespace TauCeti

include I in
variable (M) in
/-- **The contractible free loops of a manifold are locally path-connected.** The free loop space
`C(S¹, M)` is locally path-connected, so its path components are open, and the contractible free
loops `𝓛₀M` form a union of them. -/
theorem locallyPathConnectedSpace_contractibleLoops_of_isManifold :
    LocallyPathConnectedSpace (contractibleLoops M) :=
  have := ContinuousMap.locallyPathConnectedSpace_of_isManifold Circle M I
  inferInstance

include I in
variable (M) in
/-- **The contractible free loops of a manifold are semilocally simply connected.** The free loop
space `C(S¹, M)` is semilocally simply connected, and a null-homotopy of a loop of contractible
free loops stays in `𝓛₀M`, a union of path components. -/
theorem semilocallySimplyConnectedSpace_contractibleLoops_of_isManifold :
    SemilocallySimplyConnectedSpace (contractibleLoops M) :=
  have := ContinuousMap.semilocallySimplyConnectedSpace_of_isManifold Circle M I
  inferInstance

end TauCeti
