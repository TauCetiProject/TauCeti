/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom

/-!
# Rank-one Cartan data between the simply connected and the adjoint one

Let `Y` be a reflexive lattice, `h ∈ Y` and `α ∈ Hom(Y, ℤ)` with `α h = 2`, and let
`CartanDatum.rankOne α h` be the rank-one Cartan datum with coroot `h` and root `α`. For
`Y = ℤ` there are two such data up to sign: the simply connected datum of `SL₂`, with `h = 1` and
`α = 2`, and the adjoint datum of `PGL₂`, with `h = 2` and `α = 1`. Every rank-one datum lies
between them: `n ↦ n h` is a morphism from the simply connected datum to `rankOne α h`, and `α` is
a morphism from `rankOne α h` to the adjoint datum. The composite is multiplication by `2`, the map
of cocharacter lattices of the central isogeny `SL₂ → PGL₂`.

## Main definitions

* `TauCeti.CartanDatum.rankOneOfSimplyConnected`, `TauCeti.CartanDatum.rankOneToAdjoint`: the
  morphisms from the datum `TauCeti.CartanDatum.rankOneSimplyConnected` of `SL₂` and to the datum
  `TauCeti.CartanDatum.rankOneAdjoint` of `PGL₂`.
* `TauCeti.CartanDatum.rankOneIsogeny`: the morphism of the central isogeny `SL₂ → PGL₂`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 (root data, simply connected and adjoint).
-/

public section

namespace TauCeti.CartanDatum

open _root_.Module

variable {Y : Type*} [AddCommGroup Y] [IsReflexive ℤ Y] (α : Dual ℤ Y) (h : Y) (hα : α h = 2)

/-- The morphism from the datum of `SL₂` to a rank-one datum with coroot `h`, given on coweights by
`n ↦ n h`. -/
def rankOneOfSimplyConnected : Hom rankOneSimplyConnected (rankOne α h hα) where
  toLinearMap := LinearMap.toSpanSingleton ℤ Y h
  map_coroot _ := by simp
  pairing_root_map _ y := by simp [hα, mul_comm]
  symmetrizer_eq := by ext; simp

/-- The morphism from a rank-one datum with root `α` to the datum of `PGL₂`, given on coweights by
`α`. -/
def rankOneToAdjoint : Hom (rankOne α h hα) rankOneAdjoint where
  toLinearMap := α
  map_coroot _ := by simp [hα]
  pairing_root_map _ y := by simp
  symmetrizer_eq := by ext; simp

@[simp]
theorem rankOneOfSimplyConnected_toLinearMap :
    (rankOneOfSimplyConnected α h hα).toLinearMap = LinearMap.toSpanSingleton ℤ Y h := (rfl)

@[simp]
theorem rankOneToAdjoint_toLinearMap : (rankOneToAdjoint α h hα).toLinearMap = α := (rfl)

/-- The morphism of the central isogeny `SL₂ → PGL₂`, given on coweights by multiplication by
`2`. -/
def rankOneIsogeny : Hom rankOneSimplyConnected rankOneAdjoint :=
  rankOneOfSimplyConnected LinearMap.id 2 (by simp)

/-- The central isogeny is the morphism from `SL₂` to the rank-one datum `PGL₂`. -/
theorem rankOneIsogeny_def :
    rankOneIsogeny = rankOneOfSimplyConnected LinearMap.id 2 (by simp) :=
  (rfl)

@[simp]
theorem rankOneIsogeny_toLinearMap : rankOneIsogeny.toLinearMap = 2 • LinearMap.id := by
  ext
  simp [rankOneIsogeny]

/-- The composite of the two morphisms through any rank-one datum is the morphism of the central
isogeny `SL₂ → PGL₂`. -/
theorem rankOneToAdjoint_comp_rankOneOfSimplyConnected :
    (rankOneToAdjoint α h hα).comp (rankOneOfSimplyConnected α h hα) = rankOneIsogeny := by
  ext
  simp [hα]

end TauCeti.CartanDatum
