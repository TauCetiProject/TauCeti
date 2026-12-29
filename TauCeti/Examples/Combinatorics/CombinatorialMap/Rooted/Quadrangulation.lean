/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Combinatorics.CombinatorialMap.Rooted.Basic
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Quadrangulation

/-!
# Examples of rooted planar quadrangulations

A rooted planar map with one edge is the single edge or the loop, so there are two rooted planar
maps with one edge. By Tutte's bijection there are two rooted planar quadrangulations with one
face. Each of them has three vertices, so there are six pointed rooted planar quadrangulations
with one face.

The examples evaluate the two counts at `n = 1`.
-/

public section

namespace TauCeti.Examples.RootedQuadrangulation

open TauCeti.CombinatorialMap

/-- There are two rooted planar quadrangulations with one face, and six pointed ones. -/
example :
    Nat.card (RootedClass (D := Fin 4)
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) = 2 ∧
      Nat.card (PointedRootedClass (D := Fin 4)
        (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) = 6 := by
  have hrooted : Nat.card (RootedClass (D := Fin 4)
      (fun M ↦ M.IsPlanar ∧ M.IsQuadrangulation) 0) = 2 := by
    rw [← natCard_rootedClass_isPlanar_eq_isQuadrangulation (n := 1)]
    exact TauCeti.Examples.CombinatorialMap.natCard_rootedClass_isPlanar_two
  refine ⟨hrooted, ?_⟩
  rw [natCard_pointedRootedClass_isQuadrangulation_eq (n := 1), hrooted]

end TauCeti.Examples.RootedQuadrangulation
