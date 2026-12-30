/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.MapHom
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.PathComponent

/-!
# The universal covering group of an open subgroup

A path in a topological group `G` which starts at `1` stays in the identity path component of `G`,
and so do the homotopies of such paths. An open subgroup `H` of `G` is closed, so it contains this
component. Hence `H` and `G` have the same paths from `1` and the same homotopies between them, and
the inclusion `H → G` induces an isomorphism of topological groups

`UniversalCover (1 : H) ≃ₜ* UniversalCover (1 : G)`,

which sends the class of a path in `H` to its class in `G`. In particular the universal covering
group of `G` is that of its identity component, when the latter is open.

We state this for a homomorphism `i : H → G` which is an open embedding
(`TauCeti.UniversalCover.equivOfIsOpenEmbedding`), so that it applies to two subgroups of a third
group, one of which is open in the other. No local hypothesis on `G` is needed: the inverse lifts a
based path in `G` pointwise through `i`, and this lift is continuous for the compact-open topology
because `i` is an embedding.

## Main definitions

* `TauCeti.UniversalCover.equivOfIsOpenEmbedding`: the isomorphism of universal covering groups
  induced by an open embedding of topological groups.

## Main results

* `TauCeti.UniversalCover.equivOfIsOpenEmbedding_apply`: it is the homomorphism of universal
  covering groups induced by the embedding.
* `TauCeti.UniversalCover.equivOfIsOpenEmbedding_mk`: its value on the class of a path.
* `TauCeti.UniversalCover.proj_equivOfIsOpenEmbedding`,
  `TauCeti.UniversalCover.apply_proj_equivOfIsOpenEmbedding_symm`: it and its inverse lie over `i`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti.UniversalCover

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] {i : H →* G}

/-- The range of an open embedding of groups is an open, hence closed, subgroup, so it contains the
path components of its points. -/
private theorem pathComponent_subset_range (hi : IsOpenEmbedding i) {x : G} (hx : x ∈ range i) :
    pathComponent x ⊆ range i :=
  IsClopen.pathComponent_subset ⟨i.range.isClosed_of_isOpen hi.isOpen_range, hi.isOpen_range⟩ x hx

/-- A based path from `1` in `G` stays in the range of an open embedding `i : H → G` of groups. -/
private theorem mem_range_of_isOpenEmbedding (hi : IsOpenEmbedding i) (β : BasedPath (1 : G))
    (t : I) : β t ∈ range i :=
  pathComponent_subset_range hi ⟨1, map_one i⟩ (β.toPath.mem_pathComponent t)

/-- The lift through an open embedding `i : H → G` of a based path from `1` in `G`: view it in the
range of `i`, and apply the inverse of the homeomorphism of `H` onto this range. -/
private noncomputable def liftBasedPath (hi : IsOpenEmbedding i) (β : BasedPath (1 : G)) :
    BasedPath (1 : H) :=
  ⟨⟨fun t ↦ hi.isEmbedding.toHomeomorph.symm ⟨β t, mem_range_of_isOpenEmbedding hi β t⟩,
      hi.isEmbedding.toHomeomorph.symm.continuous.comp (β.val.continuous.subtype_mk _)⟩,
    hi.isEmbedding.toHomeomorph.symm_apply_eq.2 <| Subtype.ext <|
      β.source.trans (map_one i).symm⟩

/-- The lift of a based path maps back to it under `i`. -/
private theorem apply_liftBasedPath (hi : IsOpenEmbedding i) (β : BasedPath (1 : G)) (t : I) :
    i (liftBasedPath hi β t) = β t :=
  -- By definition the homeomorphism onto the range has the values of `i`.
  congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨β t, mem_range_of_isOpenEmbedding hi β t⟩)

/-- Lifting based paths through an open embedding is continuous for the compact-open topology. -/
private theorem continuous_liftBasedPath (hi : IsOpenEmbedding i) :
    Continuous (liftBasedPath hi) :=
  BasedPath.continuous_iff.2 <| hi.isEmbedding.toHomeomorph.symm.continuous.comp <|
    continuous_eval.subtype_mk fun q ↦ mem_range_of_isOpenEmbedding hi q.1 q.2

/-- Paths from `1` in `H` with homotopic images in `G` are homotopic: the homotopy stays in the
range of `i`, which contains the path component of `1`. -/
private theorem homotopic_of_map_homotopic (hi : IsOpenEmbedding i) {x : H} {p q : Path 1 x}
    (h : (p.map hi.continuous).Homotopic (q.map hi.continuous)) : p.Homotopic q := by
  let e := hi.isEmbedding.toHomeomorph
  have he : (p.map e.continuous).Homotopic (q.map e.continuous) :=
    homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset
      (pathComponent_subset_range hi (e 1).property) h
  -- The images of `p` and `q` under `e.symm ∘ e` are `p` and `q`.
  convert (he.map e.symm.toContinuousMap).pathCast
    (e.symm_apply_apply 1).symm (e.symm_apply_apply x).symm using 1 <;>
  · ext t
    exact (e.symm_apply_apply _).symm

variable [IsTopologicalGroup H]

variable (i) in
/-- The homomorphism of universal covering groups induced by `i`, continuous as `i` is. -/
private noncomputable abbrev mapHomOf (hi : IsOpenEmbedding i) :
    UniversalCover (1 : H) →ₜ* UniversalCover (1 : G) :=
  mapHom ⟨i, hi.continuous⟩

/-- The induced homomorphism sends the class of the lift of a based path to the class of that
path. -/
private theorem mapHomOf_ofBasedPath_liftBasedPath (hi : IsOpenEmbedding i)
    (β : BasedPath (1 : G)) :
    mapHomOf i hi (ofBasedPath 1 (liftBasedPath hi β)) = ofBasedPath 1 β := by
  rw [ofBasedPath_def, ofBasedPath_def, mapHom_mk]
  exact UniversalCover.ext (apply_liftBasedPath hi β 1)
    (Path.Homotopic.hpath_hext (apply_liftBasedPath hi β))

/-- The induced homomorphism of universal covering groups is bijective. -/
private theorem bijective_mapHomOf (hi : IsOpenEmbedding i) :
    Function.Bijective (mapHomOf i hi) := by
  refine ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    obtain rfl : x = y := hi.injective <|
      (proj_mapHom _ _).symm.trans <| (congrArg UniversalCover.proj hab).trans (proj_mapHom _ _)
    induction a using Path.Homotopic.Quotient.ind with | mk p
    induction b using Path.Homotopic.Quotient.ind with | mk q
    rw [mapHom_mk, mapHom_mk] at hab
    have h := Path.Homotopic.Quotient.exact (eq_of_heq (UniversalCover.mk.inj hab).2)
    exact congrArg (mk x) (Path.Homotopic.Quotient.eq.2
      (homotopic_of_map_homotopic hi (h.pathCast (map_one i) rfl)))
  · obtain ⟨β, rfl⟩ := surjective_ofBasedPath (1 : G) v
    exact ⟨_, mapHomOf_ofBasedPath_liftBasedPath hi β⟩

/-- **The universal covering group of an open subgroup.** An open embedding `i : H → G` of
topological groups induces an isomorphism of topological groups from the universal covering group of
`H` to that of `G`, the homomorphism `TauCeti.UniversalCover.mapHom` induced by `i`. -/
noncomputable def equivOfIsOpenEmbedding (hi : IsOpenEmbedding i) :
    UniversalCover (1 : H) ≃ₜ* UniversalCover (1 : G) where
  toMulEquiv := .ofBijective (mapHomOf i hi) (bijective_mapHomOf hi)
  continuous_toFun := (mapHomOf i hi).continuous
  continuous_invFun := by
    rw [(isQuotientMap_ofBasedPath (1 : G)).continuous_iff]
    refine ((continuous_ofBasedPath 1).comp (continuous_liftBasedPath hi)).congr fun β ↦ ?_
    exact ((MulEquiv.ofBijective _ (bijective_mapHomOf hi)).symm_apply_eq.2
      (mapHomOf_ofBasedPath_liftBasedPath hi β).symm).symm

/-- The isomorphism of universal covering groups induced by an open embedding `i` is the
homomorphism induced by `i`. -/
theorem equivOfIsOpenEmbedding_apply (hi : IsOpenEmbedding i) (u : UniversalCover (1 : H)) :
    equivOfIsOpenEmbedding hi u = mapHom ⟨i, hi.continuous⟩ u :=
  (rfl)

/-- The isomorphism of universal covering groups induced by an open embedding `i` lies over `i`. -/
@[simp]
theorem proj_equivOfIsOpenEmbedding (hi : IsOpenEmbedding i) (u : UniversalCover (1 : H)) :
    (equivOfIsOpenEmbedding hi u).proj = i u.proj := by
  rw [equivOfIsOpenEmbedding_apply, proj_mapHom]
  -- The bundled continuous homomorphism has the values of `i` by definition.
  rfl

/-- The inverse of the isomorphism of universal covering groups induced by an open embedding `i`
lies over `i`: the image under `i` of the endpoint is the endpoint. -/
@[simp]
theorem apply_proj_equivOfIsOpenEmbedding_symm (hi : IsOpenEmbedding i)
    (v : UniversalCover (1 : G)) : i ((equivOfIsOpenEmbedding hi).symm v).proj = v.proj := by
  rw [← proj_equivOfIsOpenEmbedding hi, ContinuousMulEquiv.apply_symm_apply]

/-- The isomorphism of universal covering groups induced by an open embedding `i` sends the class
of a path in `H` to the class of its image in `G`. -/
theorem equivOfIsOpenEmbedding_mk (hi : IsOpenEmbedding i) {x : H} (p : Path 1 x) :
    equivOfIsOpenEmbedding hi (mk x (.mk p)) =
      mk (i x) (.mk ((p.map hi.continuous).cast (map_one i).symm rfl)) := by
  rw [equivOfIsOpenEmbedding_apply, mapHom_mk]
  -- The bundled continuous homomorphism has the values of `i` by definition.
  rfl

end TauCeti.UniversalCover
