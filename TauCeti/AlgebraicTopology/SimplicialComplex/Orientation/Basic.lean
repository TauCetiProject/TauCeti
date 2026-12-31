/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

import Mathlib.Tactic.TypeStar

/-!
# Coherent triangle orientations

A triangle of an abstract simplicial complex is a cell with three vertices. Its cyclic order
is recorded by the successor permutation of those vertices. The cyclic orders are coherent
when two distinct triangles that share an edge traverse it in opposite directions.

## Main declarations

* `AbstractSimplicialComplex.CoherentOrientation` is a choice of coherent cyclic orders.
* `AbstractSimplicialComplex.CoherentOrientation.reverse` reverses all the cyclic orders.

Transport along simplicial isomorphisms is in
`TauCeti.AlgebraicTopology.SimplicialComplex.Orientation.Equiv`.

## References

The shared-edge condition is inspired by the directed edge pairing in `OrientedTriangulation`
by the PaperLib contributors.
[Google DeepMind formal-papers revision](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642)
and [public Lean adaptation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/TriangulationToDisk.lean#L42-L54).
-/

public section

namespace AbstractSimplicialComplex

variable {α : Type*} {K : AbstractSimplicialComplex α}

/-- A family of successor permutations is a coherent orientation if each permutation is a single
cycle and distinct triangles induce opposite directions on their shared edges. -/
structure IsCoherentOrientation
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) : Prop where
  /-- The successor permutation is a cycle through all three vertices. -/
  isCycleOn (c : RealizationCell K 2) : (succ c).IsCycleOn Set.univ
  /-- If two different triangles contain the same two distinct vertices, the first traverses
  their edge from `x` to `y` exactly when the second traverses it from `y` to `x`. -/
  opposite {c d : RealizationCell K 2} (hcd : c ≠ d) {x y : α} (hxy : x ≠ y)
      (hx : x ∈ c.val.val ∧ x ∈ d.val.val) (hy : y ∈ c.val.val ∧ y ∈ d.val.val) :
      succ c ⟨x, hx.1⟩ = ⟨y, hy.1⟩ ↔ succ d ⟨y, hy.2⟩ = ⟨x, hx.2⟩

/-- A cyclic ordering of each triangle's vertices that induces opposite directions along shared
edges. For an orientation `o`, `o.val c` is the successor permutation on triangle `c`. -/
abbrev CoherentOrientation (K : AbstractSimplicialComplex α) :=
  {succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val // IsCoherentOrientation succ}

namespace CoherentOrientation

/-- Reversing the cyclic order of every triangle preserves coherence. -/
def reverse (o : CoherentOrientation K) : CoherentOrientation K :=
  ⟨fun c ↦ (o.val c)⁻¹, {
    isCycleOn c := (o.property.isCycleOn c).inv
    opposite := by
      intro c d hcd x y hxy hx hy
      rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq]
      simpa only [eq_comm] using o.property.opposite hcd hxy.symm hy hx }⟩

/-- The successor of the reversed orientation is the inverse successor. -/
@[simp]
theorem reverse_val (o : CoherentOrientation K) (c : RealizationCell K 2) :
    o.reverse.val c = (o.val c)⁻¹ :=
  (rfl)

/-- Reversing all cyclic orders twice recovers the original orientation. -/
@[simp]
theorem reverse_reverse (o : CoherentOrientation K) : o.reverse.reverse = o := by
  apply Subtype.ext
  funext c
  simp only [reverse_val, inv_inv]

end CoherentOrientation

end AbstractSimplicialComplex
