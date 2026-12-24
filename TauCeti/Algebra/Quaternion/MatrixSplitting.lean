/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ReducedTrace
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SquareSplit
import TauCeti.LinearAlgebra.Matrix.Trace.Duality

/-!
# Integral obstructions to splitting a quaternion algebra

A matrix presentation identifies the reduced trace with matrix trace, even in characteristic
two. Matrix trace duality then makes the reduced trace pairing perfect. Its Gram determinant
(see Voight, *Quaternion Algebras*, §15.2) detects the resulting obstruction over the base ring,
which can disappear after extension to the fraction field.

For a symbol algebra, `QuaternionAlgebra.isUnit_of_algEquiv_matrix` forces two and both
parameters to be units. When the first parameter is a square these conditions suffice,
by the explicit splitting in `TauCeti.QuaternionAlgebra.firstSquareEquivMatrix`.
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] {c₁ c₂ c₃ a b : R}

/-- A matrix presentation takes the reduced trace to the ordinary matrix trace. -/
@[simp]
theorem trace_apply_eq_reducedTrace_of_algEquiv_matrix
    (e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) (x : ℍ[R,c₁,c₂,c₃]) :
    (e x).trace = reducedTrace c₁ c₂ c₃ x := by
  have h : (e x).trace • (1 : Matrix (Fin 2) (Fin 2) R) = reducedTrace c₁ c₂ c₃ x • 1 := by
    calc
      _ = e x + Matrix.adjugate (e x) := by
        rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, add_sub_cancel]
      _ = e (x + star x) := by rw [map_add, map_star_eq_adjugate_of_algEquiv_matrix]
      _ = _ := by rw [← coe_reducedTrace, ← coe_algebraMap, e.commutes,
        Algebra.algebraMap_eq_smul_one]
  simpa using congrFun₂ h 0 0

/-- Every matrix presentation makes the reduced trace pairing perfect over the base ring. -/
theorem isPerfPair_reducedTraceForm_of_algEquiv_matrix
    (e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) :
    (reducedTraceForm c₁ c₂ c₃).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_bijective
  constructor
  · intro x y h
    apply e.injective
    refine Matrix.ext_iff_trace_mul_right.mpr fun M => ?_
    obtain ⟨z, rfl⟩ := e.surjective M
    simpa only [← map_mul, trace_apply_eq_reducedTrace_of_algEquiv_matrix,
      reducedTraceForm_apply] using DFunLike.congr_fun h z
  · intro f
    obtain ⟨M, hM, -⟩ := (f.comp e.symm.toLinearMap).existsUnique_trace_mul_eq
    obtain ⟨x, rfl⟩ := e.surjective M
    refine ⟨x, LinearMap.ext fun y => ?_⟩
    simpa [← map_mul] using (hM (e y)).symm

/-- A symbol algebra can split over the base ring only if two and both parameters
are units there. In particular no symbol algebra splits over the integers. -/
theorem isUnit_of_algEquiv_matrix (e : ℍ[R,a,b] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) :
    IsUnit (2 : R) ∧ IsUnit a ∧ IsUnit b := by
  have h := isPerfPair_reducedTraceForm_iff.mp (isPerfPair_reducedTraceForm_of_algEquiv_matrix e)
  have h4 : (4 : R) = 2 * 2 := by norm_num
  simpa [QuadraticAlgebra.discr_def, h4, IsUnit.mul_iff, and_assoc, and_left_comm, and_comm] using h

/-- For a square first parameter the unit obstruction is also sufficient for splitting. -/
theorem nonempty_algEquiv_matrix_iff_of_isSquare (ha : IsSquare a) :
    Nonempty (ℍ[R,a,b] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) ↔
      IsUnit (2 : R) ∧ IsUnit a ∧ IsUnit b := by
  refine ⟨fun ⟨e⟩ => isUnit_of_algEquiv_matrix e, ?_⟩
  obtain ⟨x, rfl⟩ := ha
  rintro ⟨h2, hx, hb⟩
  let := h2.invertible
  rw [← sq]
  exact ⟨TauCeti.QuaternionAlgebra.firstSquareEquivMatrix
    (isUnit_mul_self_iff.mp hx).unit hb.unit⟩

end QuaternionAlgebra
