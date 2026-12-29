/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.Quaternion.ReducedTrace
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SquareSplit
import TauCeti.Algebra.Quaternion.SymbolEquiv
import TauCeti.LinearAlgebra.Matrix.Trace.Duality
import TauCeti.RingTheory.Henselian.BinaryForm

/-!
# Integral obstructions to splitting a quaternion algebra

A matrix presentation identifies the reduced trace with matrix trace, even in characteristic
two. Matrix trace duality then makes the reduced trace pairing perfect. Its Gram determinant
(see Voight, *Quaternion Algebras*, §15.2) detects the resulting obstruction over the base ring,
which can disappear after extension to the fraction field.

For a symbol algebra, `QuaternionAlgebra.isUnit_of_algEquiv_matrix` forces two and both
parameters to be units. When the first parameter is a square these conditions suffice,
by the explicit splitting in `TauCeti.QuaternionAlgebra.firstSquareEquivMatrix`. They also suffice
over a Henselian local ring with finite residue field
(`QuaternionAlgebra.nonempty_algEquiv_matrix_iff_of_henselianLocalRing`), where Hensel's lemma
solves `b = x² - a y²`. This applies to the completed local rings of a number field.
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

/-- If `2`, `a` and `b = x² - a y²` are units, then `ℍ[R,a,b]` is split: `b` is the norm of the
unit `x + y √a` of `R[√a]`. -/
theorem nonempty_algEquiv_matrix_of_eq_sq_sub_mul_sq (h2 : IsUnit (2 : R)) (ha : IsUnit a)
    (hb : IsUnit b) {x y : R} (h : b = x ^ 2 - a * y ^ 2) :
    Nonempty (ℍ[R,a,b] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) := by
  let := h2.invertible
  have hz : (⟨x, y⟩ : QuadraticAlgebra R a 0).norm = b := by
    rw [QuadraticAlgebra.norm_def, h]; ring
  have hu : IsUnit (⟨x, y⟩ : QuadraticAlgebra R a 0) :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hz ▸ hb)
  have hb' : b = (hu.unit : QuadraticAlgebra R a 0).norm * ((1 : Rˣ) : R) ^ 2 := by simp [hz]
  rw [hb']
  exact ⟨(TauCeti.QuaternionAlgebra.normMulEquiv _ _ _ hu.unit).trans
    (TauCeti.QuaternionAlgebra.secondSquareEquivMatrix ha.unit 1)⟩

/-- **Splitting over a Henselian local ring with finite residue field.** The unit obstruction is
the only one: `ℍ[R,a,b]` is split exactly when `2`, `a` and `b` are units of `R`. -/
theorem nonempty_algEquiv_matrix_iff_of_henselianLocalRing [HenselianLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] :
    Nonempty (ℍ[R,a,b] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) ↔
      IsUnit (2 : R) ∧ IsUnit a ∧ IsUnit b := by
  refine ⟨fun ⟨e⟩ ↦ isUnit_of_algEquiv_matrix e, fun ⟨h2, ha, hb⟩ ↦ ?_⟩
  obtain ⟨x, y, h⟩ := TauCeti.exists_mul_sq_add_mul_sq_eq_of_isUnit h2 isUnit_one ha.neg hb
  exact nonempty_algEquiv_matrix_of_eq_sq_sub_mul_sq h2 ha hb (x := x) (y := y)
    (by linear_combination -h)

end QuaternionAlgebra
