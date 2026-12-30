/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.AlgebraicTopology.UniversalCover.Map
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.HomotopyEquiv
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Subspace
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# The universal covering group of an open subgroup

A path in a topological group `G` which starts at `1` stays in the identity path component of `G`,
and so do the homotopies of such paths. An open subgroup `H` of `G` is closed, so it contains this
component. Hence `H` and `G` have the same paths from `1` and the same homotopies between them, and
the inclusion `H → G` induces an isomorphism of topological groups

`UniversalCover (1 : H) ≃ₜ* UniversalCover (1 : G)`,

which sends the class of a path in `H` to its class in `G`. In particular the universal covering
group of `G` is that of its identity component, when the latter is open.

We state this for a continuous homomorphism `i : H → G` which is an open embedding
(`TauCeti.UniversalCover.equivOfIsOpenEmbedding`), so that it applies to two subgroups of a third
group, one of which is open in the other.

## Main definitions

* `TauCeti.UniversalCover.equivOfIsOpenEmbedding`: the isomorphism of universal covering groups
  induced by an open embedding of topological groups.

## Main results

* `TauCeti.UniversalCover.equivOfIsOpenEmbedding_apply`: it is the map of universal covers induced
  by the embedding.
* `TauCeti.UniversalCover.equivOfIsOpenEmbedding_mk`: its value on the class of a path.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
-/

public section

open Set Topology

namespace TauCeti

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] {i : H →ₜ* G}

/-- An open embedding of topological groups has clopen range. -/
private theorem isClopen_range_of_isOpenEmbedding (hi : IsOpenEmbedding i) :
    IsClopen (range i) :=
  ⟨(i : H →* G).range.isClosed_of_isOpen hi.isOpen_range, hi.isOpen_range⟩

/-- A topological group with an open embedding into a semilocally simply connected one is
semilocally simply connected: its image is closed, so it is a union of path components. -/
private theorem semilocallySimplyConnectedSpace_of_isOpenEmbedding
    [SemilocallySimplyConnectedSpace G] (hi : IsOpenEmbedding i) :
    SemilocallySimplyConnectedSpace H :=
  have : SemilocallySimplyConnectedSpace (range i) :=
    .subtype_of_pathComponent_subset fun x hx ↦ (pathComponent_subset_component x).trans
      ((isClopen_range_of_isOpenEmbedding hi).connectedComponent_subset hx)
  hi.isEmbedding.toHomeomorph.toHomotopyEquiv.semilocallySimplyConnectedSpace

namespace UniversalCover

variable [IsTopologicalGroup H] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]

/-- The endpoint projection of the universal cover of `H`, followed by an open embedding of `H` into
`G`, is a covering map of the whole group `G`. -/
private theorem isCoveringMap_comp_projHom (hi : IsOpenEmbedding i) :
    IsCoveringMap (i.comp (projHom : UniversalCover (1 : H) →ₜ* H)) := by
  have := hi.locallyPathConnectedSpace
  have := semilocallySimplyConnectedSpace_of_isOpenEmbedding hi
  exact ((isCoveringMap_projHom (G := H)).homeomorph_comp
    hi.isEmbedding.toHomeomorph).subtypeVal_comp (isClopen_range_of_isOpenEmbedding hi)

/-- **The universal covering group of an open subgroup.** An open embedding `i : H → G` of
topological groups induces an isomorphism of topological groups from the universal covering group of
`H` to that of `G`. -/
noncomputable def equivOfIsOpenEmbedding (hi : IsOpenEmbedding i) :
    UniversalCover (1 : H) ≃ₜ* UniversalCover (1 : G) :=
  have := hi.locallyPathConnectedSpace
  have := semilocallySimplyConnectedSpace_of_isOpenEmbedding hi
  (isCoveringMap_comp_projHom hi).continuousMulEquivUniversalCover

/-- The isomorphism of universal covering groups induced by an open embedding `i` lies over `i`. -/
@[simp]
theorem proj_equivOfIsOpenEmbedding (hi : IsOpenEmbedding i) (u : UniversalCover (1 : H)) :
    (equivOfIsOpenEmbedding hi u).proj = i u.proj := by
  have := hi.locallyPathConnectedSpace
  have := semilocallySimplyConnectedSpace_of_isOpenEmbedding hi
  have h := (isCoveringMap_comp_projHom hi).continuousMulEquivUniversalCover_apply_proj u
  rwa [coe_projHom, ContinuousMonoidHom.comp_toFun, coe_projHom] at h

/-- The isomorphism of universal covering groups induced by an open embedding `i` is the map of
universal covers induced by `i`. -/
theorem equivOfIsOpenEmbedding_apply (hi : IsOpenEmbedding i) (u : UniversalCover (1 : H)) :
    equivOfIsOpenEmbedding hi u = map i.toContinuousMap (map_one i) u := by
  -- Both sides are lifts of the same map through the covering of `G`, and they agree at `1`.
  refine congrFun ((isCoveringMap (1 : G)).eq_of_comp_eq
    (map_continuous (equivOfIsOpenEmbedding hi)) (ContinuousMap.continuous _) ?_ 1 ?_) u
  · ext v
    simp
  · rw [map_one, one_def, one_def, map_mk_refl]

/-- The isomorphism of universal covering groups induced by an open embedding `i` sends the class
of a path in `H` to the class of its image in `G`. -/
theorem equivOfIsOpenEmbedding_mk (hi : IsOpenEmbedding i) {x : H} (p : Path 1 x) :
    equivOfIsOpenEmbedding hi (mk x (.mk p)) =
      mk (i x) (.mk ((p.map i.continuous).cast (map_one i).symm rfl)) := by
  rw [equivOfIsOpenEmbedding_apply, map_mk, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  -- The continuous map underlying `i` has the values of `i` by definition.
  rfl

end UniversalCover

end TauCeti
