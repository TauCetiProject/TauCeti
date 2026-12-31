/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.AlgebraicTopology.UniversalCover.Map.Basic

/-!
# Homomorphisms of universal covering groups

A continuous homomorphism `f : H → G` of topological groups sends `1` to `1`, so it induces a map of
universal covers `UniversalCover (1 : H) → UniversalCover (1 : G)`, which sends the class of a path
`p` to the class of `f ∘ p`. The group laws on both sides are pointwise multiplication of paths, so
this map is a continuous homomorphism (`TauCeti.UniversalCover.mapHom`). It lies over `f` and is
functorial in `f`. No local hypothesis on `H` or `G` is needed.

## Main definitions

* `TauCeti.UniversalCover.mapHom`: the homomorphism of universal covering groups induced by a
  continuous homomorphism.

## Main results

* `TauCeti.UniversalCover.mapHom_mk`, `TauCeti.UniversalCover.mapHom_mk_mk`: its value on a homotopy
  class of paths, and on the class of a given path.
* `TauCeti.UniversalCover.proj_mapHom`: it lies over the given homomorphism.
* `TauCeti.UniversalCover.mapHom_id`, `TauCeti.UniversalCover.mapHom_comp_mapHom`: functoriality.
-/

public section

noncomputable section

namespace TauCeti.UniversalCover

variable {G H K : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K]

/-- The map of universal covers induced by a continuous homomorphism, on the class of a path. -/
private theorem map_toContinuousMap_mk (f : H →ₜ* G) {x : H} (p : Path 1 x) :
    map f.toContinuousMap (map_one f) (mk x (.mk p)) =
      mk (f x) (.mk ((p.map f.continuous).cast (map_one f).symm rfl)) := by
  rw [map_mk, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  -- The continuous map underlying `f` has the values of `f` by definition.
  rfl

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]

/-- **The homomorphism of universal covering groups induced by a continuous homomorphism**
`f : H → G`: the class of a path `p` from `1` goes to the class of `f ∘ p`. -/
def mapHom (f : H →ₜ* G) : UniversalCover (1 : H) →ₜ* UniversalCover (1 : G) where
  toMonoidHom := .mk' (map f.toContinuousMap (map_one f)) fun a b ↦ by
    obtain ⟨x, q⟩ := a
    obtain ⟨y, r⟩ := b
    induction q using Path.Homotopic.Quotient.ind with | mk p
    induction r using Path.Homotopic.Quotient.ind with | mk p'
    rw [mk_mul_mk, map_toContinuousMap_mk, map_toContinuousMap_mk, map_toContinuousMap_mk,
      mk_mul_mk]
    -- Both paths are pointwise `f (p t * p' t) = f (p t) * f (p' t)`.
    exact UniversalCover.ext (map_mul f x y)
      (Path.Homotopic.hpath_hext fun t ↦ map_mul f (p t) (p' t))
  continuous_toFun := (map f.toContinuousMap (map_one f)).continuous

/-- The homomorphism of universal covering groups induced by `f` is the map of universal covers
induced by `f`. -/
theorem coe_mapHom (f : H →ₜ* G) : ⇑(mapHom f) = map f.toContinuousMap (map_one f) :=
  (rfl)

/-- The homomorphism induced by `f` sends a homotopy class of paths from `1` to `x` to its image
under `f`, read as a class of paths from `1` to `f x`. -/
@[simp]
theorem mapHom_mk (f : H →ₜ* G) (x : H) (q : Path.Homotopic.Quotient 1 x) :
    mapHom f (mk x q) = mk (f x) ((q.map f.toContinuousMap).cast (map_one f).symm rfl) := by
  rw [coe_mapHom, map_mk]
  -- The continuous map underlying `f` has the values of `f` by definition.
  rfl

/-- The homomorphism induced by `f` sends the class of a path to the class of its image. -/
theorem mapHom_mk_mk (f : H →ₜ* G) {x : H} (p : Path 1 x) :
    mapHom f (mk x (.mk p)) =
      mk (f x) (.mk ((p.map f.continuous).cast (map_one f).symm rfl)) := by
  rw [mapHom_mk, Path.Homotopic.Quotient.mk_cast]
  -- The class of `f ∘ p` is the image of the class of `p` by definition.
  rfl

/-- The homomorphism of universal covering groups induced by `f` lies over `f`. -/
@[simp]
theorem proj_mapHom (f : H →ₜ* G) (u : UniversalCover (1 : H)) :
    (mapHom f u).proj = f u.proj := by
  rw [coe_mapHom, proj_map]
  -- The continuous map underlying `f` has the values of `f` by definition.
  rfl

/-- The identity homomorphism induces the identity of the universal covering group. -/
@[simp]
theorem mapHom_id : mapHom (.id G) = .id (UniversalCover (1 : G)) :=
  -- The continuous map underlying `ContinuousMonoidHom.id G` is `ContinuousMap.id G` by definition.
  DFunLike.ext _ _ fun u ↦ DFunLike.congr_fun (map_id (x₀ := (1 : G))) u

/-- **Functoriality**: the composite of the induced homomorphisms is induced by the composite. -/
@[simp]
theorem mapHom_comp_mapHom (g : G →ₜ* K) (f : H →ₜ* G) :
    (mapHom g).comp (mapHom f) = mapHom (g.comp f) :=
  -- The continuous map underlying `g.comp f` is the composite of those underlying `g` and `f` by
  -- definition.
  DFunLike.ext _ _ fun u ↦
    map_map g.toContinuousMap f.toContinuousMap (map_one f) (map_one g) u

end TauCeti.UniversalCover
