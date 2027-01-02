/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.Topology.Sober

/-!
# Pushforward and pullback of the fundamental cycle

The fundamental cycle of an integral scheme `X` is the point cycle `[X]` of its generic point. This
file computes its pushforward, with any coefficient `r`, along a dominant morphism of finite type of
integral schemes locally of finite type over a field.
It also computes pullback along a dominant map from an integral scheme to an irreducible scheme.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullback_single_genericPoint`: dominant pullback preserves the
  fundamental cycle.
* `AlgebraicGeometry.Scheme.Hom.map_height_single_genericPoint`: along a dominant morphism
  `g : X ⟶ Y` of finite type, `g_* (r [X]) = r [K(X) : K(Y)] [Y]`.
* `TauCeti.AlgebraicGeometry.IsModification.map_height_single_genericPoint`: along a modification
  `f : X' ⟶ X`, for instance a finite normalization, `f_* (r [X']) = r [X]`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), §1.4.
* [The Stacks Project, Tag 02R3](https://stacks.math.columbia.edu/tag/02R3).
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

/-- A dominant morphism from an integral scheme to an irreducible scheme pulls the generic
point cycle back with multiplicity one. The target may be nonreduced, since the maximal ideal
of its generic stalk maps to zero in the field at the source generic point. -/
@[simp]
lemma AlgebraicGeometry.Scheme.Hom.pullback_single_genericPoint {X Y : Scheme.{u}}
    {R : Type*} [Semiring R] [IsLocallyNoetherian X] [IsIntegral X] [IrreducibleSpace Y]
    [DecidableEq X] [DecidableEq Y] (f : X ⟶ Y) [IsDominant f] (c : R) :
    AlgebraicCycle.pullback f (Function.locallyFinsuppWithin.single (genericPoint Y) c) =
      Function.locallyFinsuppWithin.single (genericPoint X) c := by
  ext x
  rw [Function.locallyFinsuppWithin.single_apply]
  by_cases hx : x = genericPoint X
  · subst x
    have hX : genericPoint X ∈ genericPoints X := by rw [genericPoints_eq_singleton]; rfl
    have hI : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f (genericPoint X)))).map
        (f.stalkMap (genericPoint X)).hom = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right
        (IsLocalRing.map_maximalIdeal_lt_top (f.stalkMap (genericPoint X)).hom).ne
    rw [AlgebraicCycle.pullback_apply, Function.locallyFinsuppWithin.single_apply,
      AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f
        (f.isFiberGenericPoint_of_mem_genericPoints hX), hI,
      (Submodule.quotEquivOfEqBot _ rfl).length_eq, Module.length_eq_one, ENat.toNat_one,
      f.genericPoint_eq_of_isDominant]
    simp
  · rw [ite_eq_right hx]
    exact AlgebraicCycle.pullback_single_genericPoint_apply_of_notMem_genericPoints f c
      (by rw [genericPoints_eq_singleton]; exact hx)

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
