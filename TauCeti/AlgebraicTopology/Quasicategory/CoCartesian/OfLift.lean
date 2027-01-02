/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Maps which preserve one coCartesian lift

Let `p : X ⟶ S` and `q : Y ⟶ S` be inner fibrations over a quasicategory. Since coCartesian lifts
are unique up to equivalence, a map `F : X ⟶ Y` sends all `p`-coCartesian edges with a given source
and a given image in `S` to `q`-coCartesian edges as soon as it does so for one of them
(`SSet.Edge.IsCoCartesian.map_of_map`).

## References

* J. Lurie, *Higher Topos Theory*, §2.4.1.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.Edge

variable {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S} [InnerFibration p]
  [InnerFibration q]

/-- If a map `F` sends one coCartesian lift `f` of an edge to a coCartesian edge, it does so
for every coCartesian lift `g` of this edge with the same source. -/
theorem IsCoCartesian.map_of_map {F : X ⟶ Y} {x y z : X _⦋0⦌} {f : Edge x y}
    {g : Edge x z} (hf : f.IsCoCartesian p) (hg : g.IsCoCartesian p)
    (h : p.app _ g.edge = p.app _ f.edge) (hFf : (f.map F).IsCoCartesian q) :
    (g.map F).IsCoCartesian q := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hz : p.app _ z = p.app _ y := by
    rw [← g.tgt_eq, ← f.tgt_eq, δ_naturality_apply, δ_naturality_apply, h]
  generalize ht : p.app _ y = t at hz
  obtain ⟨y', rfl⟩ : ∃ y' : (fiber p t : SSet) _⦋0⦌, y'.val = y :=
    ⟨fiber.basePoint p ht, fiber.coe_basePoint p ht⟩
  obtain ⟨z', rfl⟩ : ∃ z' : (fiber p t : SSet) _⦋0⦌, z'.val = z :=
    ⟨fiber.basePoint p hz, fiber.coe_basePoint p hz⟩
  obtain ⟨e, he, c, -⟩ := hf.exists_isEquivalence hg h
  exact hFf.of_compStruct (((he.map _).map F).isCoCartesian q) (c.map F)

end SSet.Edge
