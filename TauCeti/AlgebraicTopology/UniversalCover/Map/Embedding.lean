/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Map.Hom
import TauCeti.Topology.PathComponent

/-!
# Universal covers along an embedding which contains the path component of the basepoint

A path in a space `Y` which starts at `y₀` stays in the path component of `y₀`, and so do the
homotopies of such paths. Let `e : X → Y` be an embedding with `e x₀ = y₀` whose range contains this
path component. Then `X` and `Y` have the same paths from the basepoint and the same homotopies
between them, and `e` induces a homeomorphism

`UniversalCover x₀ ≃ₜ UniversalCover y₀`,

which sends the class of a path in `X` to the class of its image in `Y`
(`TauCeti.UniversalCover.homeomorphOfIsEmbedding`). In particular the universal cover of `Y` at `y₀`
is that of the path component of `y₀`. No local hypothesis on `Y` is needed, and the path component
need not be open: the inverse lifts a based path in `Y` pointwise through `e`, and this lift is
continuous for the compact-open topology because `e` is an embedding.

If `X` and `Y` are topological groups, based at `1`, and `e` is a homomorphism, then this
homeomorphism is an isomorphism of topological groups
(`TauCeti.UniversalCover.equivOfIsEmbedding`). It applies to the inclusion of any subgroup which
contains the identity path component, such as an open subgroup.

## Main definitions

* `TauCeti.UniversalCover.homeomorphOfIsEmbedding`: the homeomorphism of universal covers induced by
  an embedding whose range contains the path component of the basepoint.
* `TauCeti.UniversalCover.equivOfIsEmbedding`: the isomorphism of universal covering groups induced
  by an embedding of topological groups whose range contains the identity path component.

## Main results

* `TauCeti.UniversalCover.homeomorphOfIsEmbedding_apply`,
  `TauCeti.UniversalCover.equivOfIsEmbedding_apply`: they are the map, respectively the
  homomorphism, induced by the embedding.
* `TauCeti.UniversalCover.homeomorphOfIsEmbedding_mk`,
  `TauCeti.UniversalCover.equivOfIsEmbedding_mk`: their values on a homotopy class of paths.
* `TauCeti.UniversalCover.homeomorphOfIsEmbedding_mk_mk`,
  `TauCeti.UniversalCover.equivOfIsEmbedding_mk_mk`: their values on the class of a given path.
* `TauCeti.UniversalCover.proj_homeomorphOfIsEmbedding`,
  `TauCeti.UniversalCover.apply_proj_homeomorphOfIsEmbedding_symm`,
  `TauCeti.UniversalCover.proj_equivOfIsEmbedding`,
  `TauCeti.UniversalCover.apply_proj_equivOfIsEmbedding_symm`: they and their inverses lie over the
  embedding.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti.UniversalCover

/-! ### Spaces -/

section Space

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y} {e : X → Y}

/-- A based path stays in every set containing the path component of the basepoint. -/
private theorem mem_of_pathComponent_subset {S : Set Y} (hS : pathComponent y₀ ⊆ S)
    (β : BasedPath y₀) (t : I) : β t ∈ S :=
  hS (β.toPath.mem_pathComponent t)

/-- The lift of a based path through an embedding `e` whose range contains the path component of the
basepoint: view it in the range of `e`, and apply the inverse of the homeomorphism onto this
range. -/
private noncomputable def liftBasedPath (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (β : BasedPath y₀) : BasedPath x₀ :=
  ⟨⟨fun t ↦ he.toHomeomorph.symm ⟨β t, mem_of_pathComponent_subset hS β t⟩,
      he.toHomeomorph.symm.continuous.comp (β.val.continuous.subtype_mk _)⟩,
    -- By definition the homeomorphism onto the range sends `x₀` to `e x₀`, so the point of
    -- `range e` given by `β 0 = y₀ = e x₀` is its image of `x₀`.
    he.toHomeomorph.symm_apply_eq.2 <| Subtype.ext <| β.source.trans h₀.symm⟩

/-- The lift of a based path maps back to it under `e`. -/
private theorem apply_liftBasedPath (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (β : BasedPath y₀) (t : I) :
    e (liftBasedPath he h₀ hS β t) = β t :=
  -- By definition the homeomorphism onto the range has the values of `e`.
  congrArg Subtype.val
    (he.toHomeomorph.apply_symm_apply ⟨β t, mem_of_pathComponent_subset hS β t⟩)

/-- Lifting based paths through an embedding is continuous for the compact-open topology. -/
private theorem continuous_liftBasedPath (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) : Continuous (liftBasedPath he h₀ hS) :=
  BasedPath.continuous_iff.2 <| he.toHomeomorph.symm.continuous.comp <|
    continuous_eval.subtype_mk fun q ↦ mem_of_pathComponent_subset hS q.1 q.2

/-- The induced map sends the class of the lift of a based path to the class of that path. -/
private theorem map_ofBasedPath_liftBasedPath (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (β : BasedPath y₀) :
    map ⟨e, he.continuous⟩ h₀ (ofBasedPath x₀ (liftBasedPath he h₀ hS β)) = ofBasedPath y₀ β := by
  rw [ofBasedPath_def, ofBasedPath_def, map_mk, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact UniversalCover.ext (apply_liftBasedPath he h₀ hS β 1)
    (Path.Homotopic.hpath_hext (apply_liftBasedPath he h₀ hS β))

/-- The map of universal covers induced by an embedding whose range contains the path component of
the basepoint is bijective. -/
private theorem bijective_map (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) :
    Function.Bijective (map (x₀ := x₀) ⟨e, he.continuous⟩ h₀) := by
  refine ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩
  · subst h₀
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    obtain rfl : x = y := he.injective <|
      (proj_map _ _ _).symm.trans <| (congrArg UniversalCover.proj hab).trans (proj_map _ _ _)
    induction a using Path.Homotopic.Quotient.ind with | mk p
    induction b using Path.Homotopic.Quotient.ind with | mk q
    rw [map_mk, map_mk, Path.Homotopic.Quotient.cast_rfl_rfl,
      Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map] at hab
    exact congrArg (mk x) (Path.Homotopic.Quotient.eq.2 (he.homotopic_of_map_homotopic hS
      (Path.Homotopic.Quotient.exact (eq_of_heq (UniversalCover.mk.inj hab).2))))
  · obtain ⟨β, rfl⟩ := surjective_ofBasedPath y₀ v
    exact ⟨_, map_ofBasedPath_liftBasedPath he h₀ hS β⟩

/-- **The universal cover only sees the path component of the basepoint.** An embedding `e : X → Y`
with `e x₀ = y₀` whose range contains the path component of `y₀` induces a homeomorphism from the
universal cover of `X` at `x₀` to that of `Y` at `y₀`, the map `TauCeti.UniversalCover.map` induced
by `e`. -/
noncomputable def homeomorphOfIsEmbedding (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) : UniversalCover x₀ ≃ₜ UniversalCover y₀ where
  toEquiv := .ofBijective (map ⟨e, he.continuous⟩ h₀) (bijective_map he h₀ hS)
  continuous_toFun := (map ⟨e, he.continuous⟩ h₀).continuous
  continuous_invFun := by
    rw [(isQuotientMap_ofBasedPath y₀).continuous_iff]
    refine ((continuous_ofBasedPath x₀).comp (continuous_liftBasedPath he h₀ hS)).congr fun β ↦ ?_
    exact ((Equiv.ofBijective _ (bijective_map he h₀ hS)).symm_apply_eq.2
      (map_ofBasedPath_liftBasedPath he h₀ hS β).symm).symm

/-- The homeomorphism of universal covers induced by an embedding `e` is the map induced by `e`. -/
theorem homeomorphOfIsEmbedding_apply (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (u : UniversalCover x₀) :
    homeomorphOfIsEmbedding he h₀ hS u = map ⟨e, he.continuous⟩ h₀ u :=
  (rfl)

/-- The homeomorphism of universal covers induced by an embedding `e` lies over `e`. -/
@[simp]
theorem proj_homeomorphOfIsEmbedding (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (u : UniversalCover x₀) :
    (homeomorphOfIsEmbedding he h₀ hS u).proj = e u.proj := by
  rw [homeomorphOfIsEmbedding_apply, proj_map, ContinuousMap.coe_mk]

/-- The inverse of the homeomorphism of universal covers induced by an embedding `e` lies over `e`:
the image under `e` of the endpoint is the endpoint. -/
theorem apply_proj_homeomorphOfIsEmbedding_symm (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (v : UniversalCover y₀) :
    e ((homeomorphOfIsEmbedding he h₀ hS).symm v).proj = v.proj := by
  rw [← proj_homeomorphOfIsEmbedding he h₀ hS, Homeomorph.apply_symm_apply]

/-- The homeomorphism of universal covers induced by an embedding `e` sends a homotopy class of
paths in `X` from `x₀` to `x` to its image under `e`, read as a class of paths from `y₀`. -/
@[simp]
theorem homeomorphOfIsEmbedding_mk (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) (x : X) (q : Path.Homotopic.Quotient x₀ x) :
    homeomorphOfIsEmbedding he h₀ hS (mk x q) =
      mk (e x) ((q.map ⟨e, he.continuous⟩).cast h₀.symm rfl) := by
  rw [homeomorphOfIsEmbedding_apply, map_mk]
  -- The bundled continuous map has the values of `e` by definition.
  rfl

/-- The homeomorphism of universal covers induced by an embedding `e` sends the class of a path in
`X` to the class of its image in `Y`. -/
theorem homeomorphOfIsEmbedding_mk_mk (he : IsEmbedding e) (h₀ : e x₀ = y₀)
    (hS : pathComponent y₀ ⊆ range e) {x : X} (p : Path x₀ x) :
    homeomorphOfIsEmbedding he h₀ hS (mk x (.mk p)) =
      mk (e x) (.mk ((p.map he.continuous).cast h₀.symm rfl)) := by
  rw [homeomorphOfIsEmbedding_mk, Path.Homotopic.Quotient.mk_cast]
  -- The class of `e ∘ p` is the image of the class of `p` by definition.
  rfl

end Space

/-! ### Topological groups -/

section Group

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {i : H →* G}

/-- **The universal covering group only sees the identity path component.** An embedding
`i : H → G` of topological groups whose range contains the identity path component of `G` induces an
isomorphism of topological groups from the universal covering group of `H` to that of `G`, the
homomorphism `TauCeti.UniversalCover.mapHom` induced by `i`. -/
noncomputable def equivOfIsEmbedding (hi : IsEmbedding i) (hS : pathComponent (1 : G) ⊆ range i) :
    UniversalCover (1 : H) ≃ₜ* UniversalCover (1 : G) where
  toEquiv := (homeomorphOfIsEmbedding hi (map_one i) hS).toEquiv
  map_mul' u v := by
    -- By definition the homeomorphism has the values of the map induced by `i`, that is, by
    -- `coe_mapHom`, of the homomorphism induced by `i`.
    have h := map_mul (mapHom ⟨i, hi.continuous⟩) u v
    rw [coe_mapHom] at h
    exact h
  continuous_toFun := (homeomorphOfIsEmbedding hi (map_one i) hS).continuous
  continuous_invFun := (homeomorphOfIsEmbedding hi (map_one i) hS).symm.continuous

/-- The isomorphism of universal covering groups induced by an embedding `i` is the homomorphism
induced by `i`. -/
theorem equivOfIsEmbedding_apply (hi : IsEmbedding i) (hS : pathComponent (1 : G) ⊆ range i)
    (u : UniversalCover (1 : H)) :
    equivOfIsEmbedding hi hS u = mapHom ⟨i, hi.continuous⟩ u := by
  rw [coe_mapHom]
  -- By definition the isomorphism has the values of the map of universal covers induced by `i`.
  rfl

/-- The isomorphism of universal covering groups induced by an embedding `i` lies over `i`. -/
@[simp]
theorem proj_equivOfIsEmbedding (hi : IsEmbedding i) (hS : pathComponent (1 : G) ⊆ range i)
    (u : UniversalCover (1 : H)) : (equivOfIsEmbedding hi hS u).proj = i u.proj := by
  rw [equivOfIsEmbedding_apply, proj_mapHom]
  -- The bundled continuous homomorphism has the values of `i` by definition.
  rfl

/-- The inverse of the isomorphism of universal covering groups induced by an embedding `i` lies
over `i`: the image under `i` of the endpoint is the endpoint. -/
@[simp]
theorem apply_proj_equivOfIsEmbedding_symm (hi : IsEmbedding i)
    (hS : pathComponent (1 : G) ⊆ range i) (v : UniversalCover (1 : G)) :
    i ((equivOfIsEmbedding hi hS).symm v).proj = v.proj := by
  rw [← proj_equivOfIsEmbedding hi hS, ContinuousMulEquiv.apply_symm_apply]

/-- The isomorphism of universal covering groups induced by an embedding `i` sends a homotopy class
of paths in `H` from `1` to `x` to its image under `i`, read as a class of paths from `1`. -/
@[simp]
theorem equivOfIsEmbedding_mk (hi : IsEmbedding i) (hS : pathComponent (1 : G) ⊆ range i) (x : H)
    (q : Path.Homotopic.Quotient 1 x) :
    equivOfIsEmbedding hi hS (mk x q) =
      mk (i x) ((q.map ⟨i, hi.continuous⟩).cast (map_one i).symm rfl) := by
  rw [equivOfIsEmbedding_apply, mapHom_mk]
  -- The bundled continuous homomorphism has the values of `i` by definition.
  rfl

/-- The isomorphism of universal covering groups induced by an embedding `i` sends the class of a
path in `H` to the class of its image in `G`. -/
theorem equivOfIsEmbedding_mk_mk (hi : IsEmbedding i) (hS : pathComponent (1 : G) ⊆ range i) {x : H}
    (p : Path 1 x) :
    equivOfIsEmbedding hi hS (mk x (.mk p)) =
      mk (i x) (.mk ((p.map hi.continuous).cast (map_one i).symm rfl)) := by
  rw [equivOfIsEmbedding_mk, Path.Homotopic.Quotient.mk_cast]
  -- The class of `i ∘ p` is the image of the class of `p` by definition.
  rfl

end Group

end TauCeti.UniversalCover
