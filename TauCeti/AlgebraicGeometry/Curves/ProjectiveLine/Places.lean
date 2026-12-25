/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-!
# The zero place of the projective line

The rational coordinate `X₁ / X₀` has a single simple zero, at a place of degree one.
The zero place does not belong to the chart on which the inverse coordinate is regular, and it is
the place of every codimension-one point outside that chart.
-/

public section

open AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- The zero place of `X₁ / X₀`, transported from the `X`-adic place of `k(X)`. -/
noncomputable def coordinateZeroPlace : Place k (projectiveLine k).functionField :=
  (Place.adicOfIrreducible (irreducible_X (R := k))).map (functionFieldEquiv k).symm

/-- The function-field equivalence identifies the zero place with the `X`-adic place. -/
@[simp]
theorem map_coordinateZeroPlace :
    (coordinateZeroPlace k).map (functionFieldEquiv k) =
      Place.adicOfIrreducible (irreducible_X (R := k)) := by
  rw [coordinateZeroPlace, Place.map_map_symm]

/-- The zero of the coordinate is rational over the base field. -/
@[simp]
theorem degree_coordinateZeroPlace : (coordinateZeroPlace k).degree = 1 := by
  rw [coordinateZeroPlace, Place.degree_map, Place.degree_adicOfIrreducible, natDegree_X]

/-- The rational coordinate vanishes to order one at its zero place. -/
@[simp]
theorem ord_coordinateZeroPlace_coordinateFunction :
    (coordinateZeroPlace k).ord (coordinateFunction k) = 1 := by
  rw [coordinateZeroPlace, Place.ord_map, AlgEquiv.symm_symm,
    functionFieldEquiv_coordinateFunction, Place.ord_adicOfIrreducible_X_self]

/-- The rational coordinate has positive order exactly at its zero place. -/
theorem ord_coordinateFunction_pos_iff (P : Place k (projectiveLine k).functionField) :
    0 < P.ord (coordinateFunction k) ↔ P = coordinateZeroPlace k := by
  constructor
  · intro hp
    have h := P.ord_map (functionFieldEquiv k) (RatFunc.X : RatFunc k)
    rw [functionFieldEquiv_symm_X_eq_coordinateFunction] at h
    have hp' := (Place.ord_X_pos_iff (P := P.map (functionFieldEquiv k))).mp (by rwa [h])
    rw [coordinateZeroPlace, ← hp', Place.map_symm_map]
  · rintro rfl
    rw [ord_coordinateZeroPlace_coordinateFunction]
    exact zero_lt_one

/-- A codimension-one point of `D₊(X₁)` cannot represent the zero place. -/
theorem toPlace_ne_coordinateZeroPlace (x : CodimensionOnePoint (projectiveLine k))
    (hx : (x : projectiveLine k) ∈
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (coord k 1)) :
    (projectiveLine k).toPlace (k := k) (x : projectiveLine k) ≠ coordinateZeroPlace k := by
  intro hp
  have h := TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg
    (affineCoordinate k 1) hx
  rw [germToFunctionField_affineCoordinate_one, ← CodimensionOnePoint.toPlace_ord (k := k),
    hp, Place.ord_inv, ord_coordinateZeroPlace_coordinateFunction] at h
  omega

/-- A codimension-one point outside `D₊(X₁)` represents the zero place: it lies in the zero locus
of the affine coordinate `X₁ / X₀` on `D₊(X₀)`. -/
theorem toPlace_eq_coordinateZeroPlace (x : CodimensionOnePoint (projectiveLine k))
    (hx : (x : projectiveLine k) ∉
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (coord k 1)) :
    (projectiveLine k).toPlace (k := k) (x : projectiveLine k) = coordinateZeroPlace k := by
  have hx₀ : (x : projectiveLine k) ∈
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (coord k 0) :=
    ((basicOpen_coord_sup_eq_top k).ge (TopologicalSpace.Opens.mem_top _)).resolve_right hx
  have ha : affineCoordinate k 0 ≠ 0 := by
    intro h
    apply coordinateFunction_ne_zero k
    rw [← germToFunctionField_affineCoordinate_zero, h, map_zero]
  rw [← ord_coordinateFunction_pos_iff, CodimensionOnePoint.toPlace_ord,
    ← germToFunctionField_affineCoordinate_zero,
    TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_pos_iff ha hx₀ x.property,
    Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, basicOpen_affineCoordinate,
    Proj.basicOpen_mul]
  exact fun h ↦ hx h.2

end TauCeti.AlgebraicGeometry.projectiveLine
