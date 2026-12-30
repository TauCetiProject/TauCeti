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
fundamental groups is `P`. This file checks the definition on the real line and the circle, and the
universal property on the identity map of a space.

* **The real line to a point** is a plus construction relative to the whole fundamental group,
  since the real line is an acyclic space.
* **The identity of the circle** is a plus construction relative to the trivial subgroup.
* **No map out of the circle is a plus construction relative to the whole fundamental group**,
  which is infinite cyclic and so not perfect.
* **Acyclic maps out of the circle are weak homotopy equivalences**, since its fundamental group is
  commutative.
* **The identity of `X` factors through a plus construction of `X` relative to `P`**, up to
  homotopy, exactly when `P` is trivial, between spaces of CW type with `X` path-connected. This is
  the universal property for the identity.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.1 and Theorem 1.5.
-/

public section

universe u

namespace TauCeti.Examples.PlusConstruction

/-- The map from the real line to a point kills the whole fundamental group. -/
example (x : ℝ) : (ContinuousMap.const ℝ PUnit.unit).IsPlusConstruction x ⊤ :=
  ContinuousMap.isPlusConstruction_top_iff.2 inferInstance

/-- The identity of the circle is a plus construction relative to the trivial subgroup. -/
example (x : Circle) : (ContinuousMap.id Circle).IsPlusConstruction x ⊥ :=
  ContinuousMap.isPlusConstruction_id x

/-- **No map out of the circle is a plus construction relative to the whole fundamental group**: a
plus construction can only kill a perfect subgroup, and `ℤ` is not perfect. -/
theorem not_isPlusConstruction_top_circle {Y : Type} [TopologicalSpace Y] (f : C(Circle, Y))
    (x : Circle) : ¬ f.IsPlusConstruction x ⊤ := fun h ↦ by
  have := Group.IsPerfect.top_iff.1 h.isPerfect
  have := Circle.nontrivial_fundamentalGroup x
  exact Group.IsPerfect.not_isMulCommutative (FundamentalGroup Circle x) inferInstance

/-- **Every acyclic map out of the circle is a weak homotopy equivalence**: the fundamental group of
the circle is commutative, so it has no nontrivial perfect subgroup. -/
theorem isWeakHomotopyEquivalence_of_isAcyclicMap_circle {Y : Type} [TopologicalSpace Y]
    {f : C(Circle, Y)} (hf : f.IsAcyclicMap) : f.IsWeakHomotopyEquivalence :=
  hf.isWeakHomotopyEquivalence_of_isSolvable 1

/-- **A plus construction which kills something has no homotopy retraction**: between spaces of CW
type with path-connected source `X`, the identity of `X` factors up to homotopy through a plus
construction relative to `P` exactly when `P` is trivial. -/
theorem exists_comp_homotopic_id_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWType X] [CWType Y] [PathConnectedSpace X] {f : C(X, Y)} {x : X}
    {P : Subgroup (FundamentalGroup X x)} (h : f.IsPlusConstruction x P) :
    (∃ k : C(Y, X), (k.comp f).Homotopic (.id X)) ↔ P = ⊥ := by
  rw [h.exists_comp_homotopic_iff, FundamentalGroup.map_id, ← le_bot_iff]
  -- The base point `(.id X) x` is `x` by definition only, so `rw` cannot use `ker_id`.
  exact Iff.of_eq (congrArg _ MonoidHom.ker_id)

end TauCeti.Examples.PlusConstruction
