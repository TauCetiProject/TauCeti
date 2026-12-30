/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.AlgebraicTopology.UniversalCover.Map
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

* `TauCeti.UniversalCover.equivOfIsOpenEmbedding_apply`: it is the map of universal covers induced
  by the embedding.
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

/-- A based path from `1` in `G` stays in the range of an open embedding `i : H → G` of groups:
that range is an open, hence closed, subgroup, so it contains the path component of `1`. -/
private theorem mem_range_of_isOpenEmbedding (hi : IsOpenEmbedding i) (β : BasedPath (1 : G))
    (t : I) : β t ∈ range i :=
  IsClopen.pathComponent_subset ⟨i.range.isClosed_of_isOpen hi.isOpen_range, hi.isOpen_range⟩ 1
    ⟨1, map_one i⟩ (β.toPath.mem_pathComponent t)

/-- The lift through an open embedding `i : H → G` of a based path from `1` in `G`. -/
private noncomputable def liftBasedPath (hi : IsOpenEmbedding i) (β : BasedPath (1 : G)) :
    BasedPath (1 : H) :=
  ⟨⟨fun t ↦ (mem_range_of_isOpenEmbedding hi β t).choose, hi.isEmbedding.continuous_iff.2 <|
      β.val.continuous.congr fun t ↦ (mem_range_of_isOpenEmbedding hi β t).choose_spec.symm⟩,
    hi.injective <| by
      rw [ContinuousMap.coe_mk, (mem_range_of_isOpenEmbedding hi β 0).choose_spec, BasedPath.source,
        map_one]⟩

/-- The lift of a based path maps back to it under `i`. -/
private theorem apply_liftBasedPath (hi : IsOpenEmbedding i) (β : BasedPath (1 : G)) (t : I) :
    i (liftBasedPath hi β t) = β t :=
  (mem_range_of_isOpenEmbedding hi β t).choose_spec

/-- Lifting based paths through an open embedding is continuous for the compact-open topology. -/
private theorem continuous_liftBasedPath (hi : IsOpenEmbedding i) :
    Continuous (liftBasedPath hi) :=
  BasedPath.continuous_iff.2 <| hi.isEmbedding.continuous_iff.2 <| by
    simpa only [Function.comp_def, apply_liftBasedPath] using continuous_eval

variable (i) in
/-- The map of universal covers induced by a homomorphism `i : H → G`, continuous as `i` is. -/
private abbrev mapOf (hi : IsOpenEmbedding i) : C(UniversalCover (1 : H), UniversalCover (1 : G)) :=
  map ⟨i, hi.continuous⟩ (map_one i)

/-- The induced map sends the class of the lift of a based path to the class of that path. -/
private theorem mapOf_ofBasedPath_liftBasedPath (hi : IsOpenEmbedding i) (β : BasedPath (1 : G)) :
    mapOf i hi (ofBasedPath 1 (liftBasedPath hi β)) = ofBasedPath 1 β := by
  rw [ofBasedPath_def, ofBasedPath_def, map_mk, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact UniversalCover.ext (apply_liftBasedPath hi β 1)
    (Path.Homotopic.hpath_hext (apply_liftBasedPath hi β))

/-- Based paths in `G` with the same class have lifts with the same class: a homotopy between them
stays in the path component of `1`, so it lifts through `i` too. -/
private theorem ofBasedPath_liftBasedPath_eq (hi : IsOpenEmbedding i) {β β' : BasedPath (1 : G)}
    (h : ofBasedPath 1 β = ofBasedPath 1 β') :
    ofBasedPath 1 (liftBasedPath hi β) = ofBasedPath 1 (liftBasedPath hi β') := by
  have hend : BasedPath.endpoint (liftBasedPath hi β) = BasedPath.endpoint (liftBasedPath hi β') :=
    hi.injective <| by
      rw [BasedPath.endpoint_def, BasedPath.endpoint_def, apply_liftBasedPath, apply_liftBasedPath]
      exact endpoint_eq_of_ofBasedPath_eq h
  obtain ⟨F⟩ := toPath_homotopic_of_ofBasedPath_eq h
  -- Each value of the homotopy is joined to `F (s, 0) = 1`, so it lies in the range of `i`.
  have hF (q : I × I) : F q ∈ range i :=
    mem_range_of_isOpenEmbedding hi (.ofPath (F.eval q.1)) q.2
  refine ofBasedPath_eq_of_homotopic_toPath hend <|
    Path.homotopic_of_continuous_square (fun q ↦ (hF q).choose)
      (hi.isEmbedding.continuous_iff.2 ?_) (fun t ↦ hi.injective ?_) (fun t ↦ hi.injective ?_)
      (fun s ↦ hi.injective ?_) (fun s ↦ hi.injective ?_)
  · simpa only [Function.comp_def, fun q ↦ (hF q).choose_spec] using F.continuous
  all_goals rw [(hF _).choose_spec]
  -- The edges of the homotopy are the paths `β`, `β'` and their endpoints, which the lifts lift.
  · exact (F.apply_zero t).trans (apply_liftBasedPath hi β t).symm
  · exact (F.apply_one t).trans (apply_liftBasedPath hi β' t).symm
  · exact (F.source s).trans (map_one i).symm
  · exact (F.target s).trans (apply_liftBasedPath hi β' 1).symm

/-- The induced map on universal covers is bijective. -/
private theorem bijective_mapOf (hi : IsOpenEmbedding i) : Function.Bijective (mapOf i hi) := by
  refine ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩
  · -- Every based path `α` in `H` is the lift of its image in `G`.
    have hlift (α : BasedPath (1 : H)) : ∃ β, liftBasedPath hi β = α :=
      ⟨⟨(⟨i, hi.continuous⟩ : C(H, G)).comp α.val, by simp⟩,
        BasedPath.ext fun t ↦ hi.injective (apply_liftBasedPath hi _ t)⟩
    obtain ⟨α, rfl⟩ := surjective_ofBasedPath (1 : H) a
    obtain ⟨α', rfl⟩ := surjective_ofBasedPath (1 : H) b
    obtain ⟨β, rfl⟩ := hlift α
    obtain ⟨β', rfl⟩ := hlift α'
    rw [mapOf_ofBasedPath_liftBasedPath, mapOf_ofBasedPath_liftBasedPath] at hab
    exact ofBasedPath_liftBasedPath_eq hi hab
  · obtain ⟨β, rfl⟩ := surjective_ofBasedPath (1 : G) v
    exact ⟨_, mapOf_ofBasedPath_liftBasedPath hi β⟩

variable [IsTopologicalGroup H]

/-- **The universal covering group of an open subgroup.** An open embedding `i : H → G` of
topological groups induces an isomorphism of topological groups from the universal covering group of
`H` to that of `G`, the map of universal covers induced by `i`. -/
noncomputable def equivOfIsOpenEmbedding (hi : IsOpenEmbedding i) :
    UniversalCover (1 : H) ≃ₜ* UniversalCover (1 : G) where
  toEquiv := .ofBijective _ (bijective_mapOf hi)
  map_mul' a b := by
    obtain ⟨x, q⟩ := a
    obtain ⟨y, r⟩ := b
    induction q using Quotient.inductionOn with | h p => ?_
    induction r using Quotient.inductionOn with | h p' => ?_
    change mapOf i hi (mk x (.mk p) * mk y (.mk p')) =
      mapOf i hi (mk x (.mk p)) * mapOf i hi (mk y (.mk p'))
    rw [mk_mul_mk, map_mk, map_mk, map_mk, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_cast, mk_mul_mk]
    -- Both paths are pointwise `i (p t * p' t) = i (p t) * i (p' t)`.
    exact UniversalCover.ext (map_mul i x y)
      (Path.Homotopic.hpath_hext fun t ↦ map_mul i (p t) (p' t))
  continuous_toFun := (mapOf i hi).continuous
  continuous_invFun := by
    rw [(isQuotientMap_ofBasedPath (1 : G)).continuous_iff]
    refine ((continuous_ofBasedPath 1).comp (continuous_liftBasedPath hi)).congr fun β ↦ ?_
    exact ((Equiv.ofBijective _ (bijective_mapOf hi)).symm_apply_eq.2
      (mapOf_ofBasedPath_liftBasedPath hi β).symm).symm

/-- The isomorphism of universal covering groups induced by an open embedding `i` is the map of
universal covers induced by `i`. -/
theorem equivOfIsOpenEmbedding_apply (hi : IsOpenEmbedding i) (u : UniversalCover (1 : H)) :
    equivOfIsOpenEmbedding hi u = map (⟨i, hi.continuous⟩ : C(H, G)) (map_one i) u :=
  (rfl)

/-- The isomorphism of universal covering groups induced by an open embedding `i` lies over `i`. -/
@[simp]
theorem proj_equivOfIsOpenEmbedding (hi : IsOpenEmbedding i) (u : UniversalCover (1 : H)) :
    (equivOfIsOpenEmbedding hi u).proj = i u.proj := by
  rw [equivOfIsOpenEmbedding_apply, proj_map, ContinuousMap.coe_mk]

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
  rw [equivOfIsOpenEmbedding_apply, map_mk, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  -- The continuous map underlying `i` has the values of `i` by definition.
  rfl

end TauCeti.UniversalCover
