/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Singular.Cubical.Basic
public import TauCeti.Topology.Category.TopPair

/-!
# The fundamental cube of the interval

The interval `[0, 1]` is a compact `1`-manifold with interior `(0, 1)`
(`TauCeti.Examples.intervalInterior`) and boundary its two endpoints. Its fundamental chain
relative to the endpoints is the `1`-cube `y ↦ y 0` (`TauCeti.Examples.intervalCube`), which sends
the boundary of the cube to the endpoints
(`TauCeti.Examples.mapsTo_intervalCube_cubeBoundary`).

These are shared by the worked examples `[0, 1] ⊔ S¹` and `[0, 1] × [0, 1]`.
-/

public section

open Set TopPair unitInterval

namespace TauCeti.Examples

/-- The inclusion of the interior `(0, 1)` of the interval in `[0, 1]`. -/
abbrev intervalInterior : Ioo (0 : I) 1 → I := Subtype.val

/-- The `1`-cube `y ↦ y 0` of the interval. -/
abbrev intervalCube : SingularCube I 1 := (Homeomorph.funUnique (Fin 1) I).toContinuousMap

/-- The `1`-cube `y ↦ y 0` of the interval sends the boundary of the cube to the endpoints `{0, 1}`,
the complement of `(0, 1)`. -/
theorem mapsTo_intervalCube_cubeBoundary :
    MapsTo intervalCube (Cube.boundary (Fin 1))
      (range (ofSubset (X := TopCat.of I) (range intervalInterior)ᶜ).map) := by
  rintro y ⟨i, hi⟩
  refine ⟨⟨y 0, fun ⟨s, hs⟩ ↦ ?_⟩, rfl⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases hi with hi | hi
  · exact (s.prop.1.trans_eq (hs.trans hi)).false
  · exact (s.prop.2.trans_eq (hs.trans hi).symm).false

end TauCeti.Examples
