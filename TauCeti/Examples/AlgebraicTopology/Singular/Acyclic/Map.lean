/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.Map
public import TauCeti.Examples.AlgebraicTopology.Singular.Acyclic.Space

/-!
# Acyclic maps: checks

A map is acyclic (`ContinuousMap.IsAcyclicMap`) if each of its homotopy fibres is an acyclic
space. This file checks the definition on three maps between a point, the real line and the circle.

* **The real line to a point** is acyclic, since the real line is an acyclic space.
* **The circle to a point** is not acyclic, although the circle is path-connected: its homotopy
  fibre is the circle itself, which is not acyclic.
* **A point into the circle** is not acyclic: an acyclic map is an isomorphism on integral
  homology, but the first integral homology group of the circle is `ℤ`, while that of a point
  vanishes.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.
-/

public section

namespace TauCeti.Examples.AcyclicMap

open CategoryTheory Limits AlgebraicTopology

/-- The map from the real line to a point is acyclic. -/
example : (ContinuousMap.const ℝ PUnit.unit).IsAcyclicMap :=
  (ContinuousMap.isAcyclicMap_iff_isAcyclicSpace _).2 inferInstance

/-- **The map from the circle to a point is not acyclic**: its homotopy fibre is the circle. -/
theorem not_isAcyclicMap_const_circle : ¬ (ContinuousMap.const Circle PUnit.unit).IsAcyclicMap :=
  fun h ↦ AcyclicSpace.not_isAcyclicSpace_circle
    ((ContinuousMap.isAcyclicMap_iff_isAcyclicSpace _).1 h)

/-- **The inclusion of a point into the circle is not acyclic**: it is not an isomorphism on the
first integral homology group, which is `ℤ` for the circle and zero for a point. -/
theorem not_isAcyclicMap_const_point_circle :
    ¬ (ContinuousMap.const PUnit.{1} (1 : Circle)).IsAcyclicMap := fun h ↦ by
  have := h.isIso_singularHomologyMap 1
  exact not_subsingleton (ULift.{0} ℤ) <| ModuleCat.subsingleton_of_isZero <|
    (isZero_singularHomologyFunctor_of_contractibleSpace _ (TopCat.of PUnit.{1})
      one_ne_zero).of_iso ((Circle.singularHomologyOneIso
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).symm ≪≫ (@asIso _ _ _ _ _ this).symm)

end TauCeti.Examples.AcyclicMap
