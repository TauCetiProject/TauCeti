/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Star

/-!
# Star trees with arms of length one

* The tripod, the star tree with three arms of length `1`, is a real tree.
* For four leaves of a star tree with arms of length `1`, the three sums of opposite distances in
  the four-point condition are equal to `4`. So the largest of the three sums can be attained three
  times, and not only twice.
-/

public section

namespace TauCeti.Examples.StarTree

variable {ι : Type*}

/-- The leaves of the star tree with arms of length `1`. -/
noncomputable abbrev unitLeaf (i : ι) : StarTree fun _ : ι ↦ 1 := .leaf _ i

/-- Two leaves on different arms of length `1` are at distance `2`. -/
theorem dist_unitLeaf {i j : ι} (h : i ≠ j) : dist (unitLeaf i) (unitLeaf j) = 2 := by
  norm_num [StarTree.dist_leaf_leaf h]

/-- The tripod is a real tree. -/
example : IsRealTree (StarTree fun _ : Fin 3 ↦ 1) :=
  isRealTree_starTree _

/-- For four leaves on different arms of length `1`, the three sums of opposite distances in the
four-point condition are equal to `4`. -/
example {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    dist (unitLeaf i) (unitLeaf j) + dist (unitLeaf k) (unitLeaf l) = 4 ∧
      dist (unitLeaf i) (unitLeaf k) + dist (unitLeaf j) (unitLeaf l) = 4 ∧
      dist (unitLeaf i) (unitLeaf l) + dist (unitLeaf j) (unitLeaf k) = 4 := by
  norm_num [dist_unitLeaf, *]

end TauCeti.Examples.StarTree
