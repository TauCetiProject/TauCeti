/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Examples.RepresentationTheory.Species.RealComplex
public import TauCeti.RepresentationTheory.Species.FiniteCartan
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical

/-!
# Complex and quaternionic examples of the Cartan criterion

The arrow from the reals to the complex numbers has Cartan type `B₂`, hence a
positive definite Tits form. For the arrow to the quaternions the form vanishes
on the dimension vector `(2, 1)`, which rules out finite Cartan type. The latter
calculation works over any linearly ordered ground field.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1.
-/

public section

namespace TauCeti.FieldSpecies

/-- The Tits form of the real–complex species is positive definite. -/
theorem titsForm_realComplex_posDef {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Algebra ℚ R] :
    ((ofDivisionAlgebra ℝ ℂ).titsForm (R := R)).PosDef := by
  rw [titsForm_posDef_iff_isFiniteType]
  have h := isFiniteType_cartanMatrix_B 2
  rw [← cartanMatrix_realComplex] at h
  simpa using h.submatrix finTwoEquiv.symm.injective

variable (k : Type*) [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- The quaternionic arrow has a square for its Tits form in source–target coordinates. -/
theorem titsForm_quaternion_eq_sq {R : Type*} [CommRing R] (x : Bool → R) :
    (ofDivisionAlgebra k (Quaternion k)).titsForm x = (x false - 2 * x true) ^ 2 := by
  rw [titsForm_ofDivisionAlgebra, Quaternion.finrank_eq_four]
  push_cast
  ring

/-- The Cartan matrix of the quaternionic arrow is of infinite type. -/
theorem not_isFiniteType_cartanMatrix_quaternion :
    ¬ IsFiniteType (ofDivisionAlgebra k (Quaternion k)).cartanMatrix := by
  rw [← titsForm_posDef_iff_isFiniteType (R := ℚ)]
  let x : Bool → ℚ := fun i ↦ bif i then 1 else 2
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h true)
  intro h
  have hpos := h x hx
  rw [titsForm_quaternion_eq_sq] at hpos
  norm_num [x] at hpos

end TauCeti.FieldSpecies
