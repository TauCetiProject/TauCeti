/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.PlusConstruction
public import Mathlib.Analysis.Complex.Circle
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Plus constructions: checks

A map `f` is a plus construction relative to a subgroup `P` of the fundamental group of its source
(`ContinuousMap.IsPlusConstruction`) if it is acyclic and the kernel of the map it induces on
fundamental groups is `P`. This file checks the definition on the real line and the circle.

* **The real line to a point** is a plus construction relative to the whole fundamental group,
  since the real line is an acyclic space.
* **The identity of the circle** is a plus construction relative to the trivial subgroup.
* **No map out of the circle is a plus construction relative to the whole fundamental group**,
  which is infinite cyclic and so not perfect.
* **Acyclic maps out of the circle are weak homotopy equivalences**, since its fundamental group is
  commutative.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.1.
-/

public section

namespace TauCeti.Examples.PlusConstruction

/-- The map from the real line to a point kills the whole fundamental group. -/
example (x : ℝ) : (ContinuousMap.const ℝ PUnit.unit).IsPlusConstruction x ⊤ :=
  ContinuousMap.isPlusConstruction_top_iff.2 inferInstance

/-- The identity of the circle is a plus construction relative to the trivial subgroup. -/
example (x : Circle) : (ContinuousMap.id Circle).IsPlusConstruction x ⊥ :=
  ContinuousMap.isPlusConstruction_id x

private theorem isMulCommutative_fundamentalGroup_circle (x : Circle) :
    IsMulCommutative (FundamentalGroup Circle x) :=
  (Circle.fundamentalGroupMulEquiv x).symm.surjective.isMulCommutative

/-- **No map out of the circle is a plus construction relative to the whole fundamental group**: a
plus construction can only kill a perfect subgroup, and `ℤ` is not perfect. -/
theorem not_isPlusConstruction_top_circle {Y : Type} [TopologicalSpace Y] (f : C(Circle, Y))
    (x : Circle) : ¬ f.IsPlusConstruction x ⊤ := fun h ↦ by
  have := Group.IsPerfect.top_iff.1 h.isPerfect
  have := Circle.nontrivial_fundamentalGroup x
  exact Group.IsPerfect.not_isMulCommutative _ (isMulCommutative_fundamentalGroup_circle x)

/-- **Every acyclic map out of the circle is a weak homotopy equivalence**: the fundamental group of
the circle is commutative, so it has no nontrivial perfect subgroup. -/
theorem isWeakHomotopyEquivalence_of_isAcyclicMap_circle {Y : Type} [TopologicalSpace Y]
    {f : C(Circle, Y)} (hf : f.IsAcyclicMap) : f.IsWeakHomotopyEquivalence := by
  have := isMulCommutative_fundamentalGroup_circle 1
  have : Group.IsSolvable (FundamentalGroup Circle 1) :=
    Group.isSolvable_of_comm mul_comm'
  exact hf.isWeakHomotopyEquivalence_of_isSolvable 1

end TauCeti.Examples.PlusConstruction
