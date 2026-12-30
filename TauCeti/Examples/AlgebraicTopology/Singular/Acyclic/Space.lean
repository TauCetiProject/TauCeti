/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.Space
public import TauCeti.AlgebraicTopology.Singular.Circle

/-!
# Acyclic spaces: checks

A space is acyclic (`TauCeti.IsAcyclicSpace`) if it is path-connected and its integral singular
homology vanishes in every positive degree. This file checks the definition on four spaces.

* **A point and the real line** are acyclic, since they are contractible.
* **The empty space** is not acyclic, since it is not path-connected. Its reduced homology vanishes
  in every degree all the same, so the nonemptiness in
  `TauCeti.isAcyclicSpace_iff_isZero_reducedSingularHomology` cannot be dropped. Its map to a
  point is not an isomorphism on `H₀`, which is zero for the empty space and not for a point.
* **The circle** is not acyclic: its first integral homology group is `ℤ`
  (`Circle.singularHomologyOneIso`).

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.3.
-/

public section

namespace TauCeti.Examples.AcyclicSpace

open CategoryTheory Limits AlgebraicTopology

/-- A point is acyclic. -/
example : IsAcyclicSpace PUnit.{1} :=
  inferInstance

/-- The real line is acyclic, since it is contractible. -/
example : IsAcyclicSpace ℝ :=
  inferInstance

/-- The empty space is not acyclic. -/
example : ¬ IsAcyclicSpace Empty :=
  fun _ ↦ isEmptyElim (PathConnectedSpace.nonempty (X := Empty)).some

/-- The reduced integral homology of the empty space vanishes in every degree, although the empty
space is not acyclic. -/
example (n : ℕ) : IsZero ((reducedSingularHomologyFunctor
    (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) n).obj (TopCat.of Empty)) :=
  isZero_reducedSingularHomologyFunctor_of_isEmpty _ _ n

/-- The map from the empty space to a point is not an isomorphism on integral homology in degree
zero: `H₀` of the empty space is zero, and `H₀` of a point is not. -/
example : ¬ IsIso (((singularHomologyFunctor (ModuleCat.{0} (ULift.{0} ℤ)) 0).obj
    (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).map
      (TopCat.isTerminalPUnit.from (TopCat.of Empty))) := fun h ↦
  not_isZero_singularHomology_zero (X := TopCat.of PUnit.{1}) _
    (fun h₀ ↦ not_subsingleton (ULift.{0} ℤ) (ModuleCat.subsingleton_of_isZero h₀))
    ((isZero_singularHomology_of_isEmpty _ (TopCat.of Empty) 0).of_iso (@asIso _ _ _ _ _ h).symm)

/-- **The circle is not acyclic**: its first integral homology group is `ℤ`. -/
theorem not_isAcyclicSpace_circle : ¬ IsAcyclicSpace Circle := fun h ↦
  not_subsingleton (ULift.{0} ℤ) <| ModuleCat.subsingleton_of_isZero <|
    (h.isZero_singularHomology 0).of_iso
      (Circle.singularHomologyOneIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).symm

end TauCeti.Examples.AcyclicSpace
