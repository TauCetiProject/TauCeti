/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

/-!
# Pushforward of the fundamental cycle

The fundamental cycle of an integral scheme `X` is the point cycle `[X]` of its generic point. This
file computes its pushforward, with any coefficient `r`, along a dominant morphism of finite type of
integral schemes locally of finite type over a field.

## Main results

* `AlgebraicGeometry.Scheme.Hom.map_height_single_genericPoint`: along a dominant morphism
  `g : X ⟶ Y` of finite type, `g_* (r [X]) = r [K(X) : K(Y)] [Y]`.
* `TauCeti.AlgebraicGeometry.IsModification.map_height_single_genericPoint`: along a modification
  `f : X' ⟶ X`, for instance a finite normalization, `f_* (r [X']) = r [X]`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), §1.4.
* [The Stacks Project, Tag 02R3](https://stacks.math.columbia.edu/tag/02R3).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

/-- Along a dominant morphism `g : X ⟶ Y` of finite type of integral schemes locally of finite type
over a field, the pushforward of the fundamental cycle with coefficient `r` is
`g_* (r [X]) = r [K(X) : K(Y)] [Y]`. The degree is zero if the extension of function fields is
infinite. -/
theorem AlgebraicGeometry.Scheme.Hom.map_height_single_genericPoint {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (g : X ⟶ Y) [IsDominant g] [LocallyOfFiniteType g]
    [QuasiCompact g] (k : Type u) [Field k] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [DecidableEq X] [DecidableEq Y] {R : Type*}
    [Semiring R] (r : R) :
    AlgebraicCycle.map g height height
        (Function.locallyFinsuppWithin.single (genericPoint X) r) =
      Function.locallyFinsuppWithin.single (genericPoint Y)
        (r * g.toRationalMap.topologicalDegree) := by
  refine induced_over (Spec (.of k)) g fun {_ _ _} ↦ ?_
  rw [AlgebraicCycle.map_height_single k, g.genericPoint_eq_of_isDominant,
    topologicalDegree_toRationalMap, finrank_fieldRange_functionFieldMap_eq_residueDegree]

/-- For a modification `f : X' ⟶ X` of integral schemes locally of finite type over a field, for
instance a blow-up or a finite normalization, the pushforward of the fundamental cycle with
coefficient `r` is `f_* (r [X']) = r [X]`. -/
theorem TauCeti.AlgebraicGeometry.IsModification.map_height_single_genericPoint {X' X : Scheme.{u}}
    [IsIntegral X'] [IsIntegral X] (f : X' ⟶ X) [IsModification f] (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [DecidableEq X']
    [DecidableEq X] {R : Type*} [Semiring R] (r : R) :
    AlgebraicCycle.map f height height
        (Function.locallyFinsuppWithin.single (genericPoint X') r) =
      Function.locallyFinsuppWithin.single (genericPoint X) r := by
  rw [f.map_height_single_genericPoint k, IsModification.topologicalDegree_toRationalMap,
    Nat.cast_one, mul_one]
