/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Generator
import TauCeti.Data.Finset.Basic

/-!
# Flipping a direction of a plumbing cube

A cube `(x, S)` of the lattice `ℤ^V` can be enlarged by a direction `v ∉ S`, or shrunk by a
direction `v ∈ S`, in two ways: keeping its base `x` fixed (`TauCeti.PlumbingCube.flipLower`), or
keeping fixed its vertex `x + ∑_{u ∈ S} E_u` furthest from the base
(`TauCeti.PlumbingCube.flipUpper`). Both operations are involutions. They are the moves of the
matchings of cubes which contract lattice complexes. The lower flip keeps the characteristic weight
of the cube when the weight does not increase from the base in the direction `v`, and the upper flip
keeps it when the weight does not increase from the furthest vertex in the direction `-v`.

## Main definitions

* `TauCeti.PlumbingCube.flipLower`: flip a direction, keeping the base.
* `TauCeti.PlumbingCube.flipUpper`: flip a direction, keeping the vertex furthest from the base.

## Main results

* `TauCeti.PlumbingCube.flipLower_flipLower` and `TauCeti.PlumbingCube.flipUpper_flipUpper`: both
  flips are involutions.
* `TauCeti.PlumbingCube.cubeVertex_flipUpper`: the upper flip keeps the vertex furthest from the
  base.
* `TauCeti.PlumbingCube.characteristicWeight_flipLower` and
  `TauCeti.PlumbingCube.characteristicWeight_flipUpper`: criteria for the flips to keep the
  characteristic weight.
-/

public section

open scoped symmDiff

namespace TauCeti

namespace PlumbingCube

open PlumbingGraph (cubeVertex cubeVertex_apply)

variable {V : Type*} [DecidableEq V]

/-- Adjoin the direction `v` to a cube, or remove it, keeping the base. -/
def flipLower (v : V) (C : PlumbingCube V) : PlumbingCube V :=
  ⟨C.base, C.directions ∆ {v}⟩

/-- Adjoin the direction `v` to a cube, or remove it, keeping the vertex furthest from the base: the
base moves by `-E_v` when `v` is adjoined, and by `E_v` when it is removed. -/
def flipUpper (v : V) (C : PlumbingCube V) : PlumbingCube V :=
  ⟨if v ∈ C.directions then C.base + Pi.single v 1 else C.base - Pi.single v 1,
    C.directions ∆ {v}⟩

/-- Flipping a direction with the base fixed keeps the base. -/
@[simp]
theorem flipLower_base (v : V) (C : PlumbingCube V) : (flipLower v C).base = C.base :=
  (rfl)

/-- Flipping a direction with the base fixed flips it in the set of directions. -/
@[simp]
theorem flipLower_directions (v : V) (C : PlumbingCube V) :
    (flipLower v C).directions = C.directions ∆ {v} :=
  (rfl)

/-- Flipping a direction with the furthest vertex fixed flips it in the set of directions. -/
@[simp]
theorem flipUpper_directions (v : V) (C : PlumbingCube V) :
    (flipUpper v C).directions = C.directions ∆ {v} :=
  (rfl)

/-- Flipping a direction with the furthest vertex fixed moves the base by `E_v` if the direction is
removed, and by `-E_v` if it is adjoined. -/
theorem flipUpper_base (v : V) (C : PlumbingCube V) : (flipUpper v C).base =
    if v ∈ C.directions then C.base + Pi.single v 1 else C.base - Pi.single v 1 :=
  (rfl)

/-- Flipping a direction twice, keeping the base, gives back the cube. -/
@[simp]
theorem flipLower_flipLower (v : V) (C : PlumbingCube V) : flipLower v (flipLower v C) = C := by
  ext1 <;> simp [flipLower]

/-- Flipping a direction twice, keeping the vertex furthest from the base, gives back the cube. -/
@[simp]
theorem flipUpper_flipUpper (v : V) (C : PlumbingCube V) : flipUpper v (flipUpper v C) = C := by
  by_cases hv : v ∈ C.directions <;> ext1 <;> simp [flipUpper, hv, Finset.mem_symmDiff]

/-- Flipping a direction keeps the vertex of the cube furthest from the base. -/
theorem cubeVertex_flipUpper (v : V) (C : PlumbingCube V) :
    cubeVertex (flipUpper v C).base (flipUpper v C).directions =
      cubeVertex C.base C.directions := by
  ext i
  by_cases hv : v ∈ C.directions <;> by_cases hi : i = v <;>
    simp_all [flipUpper, cubeVertex_apply, Finset.mem_symmDiff]

variable [Fintype V] {P : PlumbingGraph V} {k : P.characteristicVectors}

/-- If the weight does not increase from the base of a cube in the direction `v`, flipping `v` and
keeping the base does not change the characteristic weight of the cube. -/
theorem characteristicWeight_flipLower {v : V} {C : PlumbingCube V}
    (h : P.characteristicWeight k (C.base + Pi.single v 1) ≤ P.characteristicWeight k C.base) :
    characteristicWeight P k (flipLower v C) = characteristicWeight P k C := by
  obtain ⟨y, E⟩ := C
  simp only [flipLower, characteristicWeight_mk, Finset.symmDiff_singleton]
  split_ifs with hv
  · rw [← PlumbingGraph.characteristicCubeWeight_insert_eq_of_le (E := E.erase v) h,
      Finset.insert_erase hv]
  · exact PlumbingGraph.characteristicCubeWeight_insert_eq_of_le h

/-- If the weight does not increase in the direction `-v` from the vertex of a cube furthest from
its base, flipping `v` and keeping this vertex does not change the characteristic weight of the
cube. -/
theorem characteristicWeight_flipUpper {v : V} {C : PlumbingCube V}
    (h : P.characteristicWeight k (cubeVertex C.base C.directions - Pi.single v 1) ≤
      P.characteristicWeight k (cubeVertex C.base C.directions)) :
    characteristicWeight P k (flipUpper v C) = characteristicWeight P k C := by
  have key {C : PlumbingCube V} (hv : v ∉ C.directions)
      (h : P.characteristicWeight k (cubeVertex C.base C.directions - Pi.single v 1) ≤
        P.characteristicWeight k (cubeVertex C.base C.directions)) :
      characteristicWeight P k (flipUpper v C) = characteristicWeight P k C := by
    obtain ⟨y, E⟩ := C
    simp only at hv h
    simp only [flipUpper, characteristicWeight_mk, hv, ite_false, Finset.symmDiff_singleton]
    exact PlumbingGraph.characteristicCubeWeight_sub_single_insert_eq_of_le hv h
  by_cases hv : v ∈ C.directions
  · -- Flip back from the cube without the direction `v`, which has the same furthest vertex.
    have h' := key (C := flipUpper v C) (by simp [Finset.mem_symmDiff, hv])
      (by rwa [cubeVertex_flipUpper])
    rw [← h', flipUpper_flipUpper]
  · exact key hv h

end PlumbingCube

end TauCeti
