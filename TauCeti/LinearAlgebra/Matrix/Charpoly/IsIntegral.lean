/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.RingTheory.PolynomialLaw.Determinant.Integral

/-!
# Integrality of a matrix and of its characteristic polynomial

Let `A` be a commutative algebra over a commutative ring `O`. A square matrix over `A` is integral
over `O` exactly when the coefficients of its characteristic polynomial are integral over `O`. The
direct implication is `TauCeti.Determinant.isIntegral_coeff_charpoly` for the determinant of
matrices.

## Main results

* `Matrix.isIntegral_iff_isIntegral_charpoly_coeff`: the criterion.
* `Matrix.isIntegral_inv_of_isIntegral_charpoly_coeff`: the inverse of a matrix is
  integral if the coefficients of the characteristic polynomial and the determinant of the inverse
  are integral.
-/

public section

open Polynomial

namespace Matrix

variable {O A n : Type*} [CommRing O] [CommRing A] [Algebra O A] [Fintype n] [DecidableEq n]

/-- The coefficients of the characteristic polynomial of an integral matrix are integral. -/
theorem isIntegral_charpoly_coeff (M : Matrix n n A) (hM : IsIntegral O M) (i : ℕ) :
    IsIntegral O (M.charpoly.coeff i) := by
  simpa only [TauCeti.Determinant.charpoly_algHomDet, AlgHom.id_apply] using
    (TauCeti.Determinant.algHomDet (AlgHom.id A (Matrix n n A))).isIntegral_coeff_charpoly hM i

/-- A matrix is integral if the coefficients of its characteristic polynomial are
integral. -/
theorem isIntegral_of_isIntegral_charpoly_coeff (M : Matrix n n A)
    (hM : ∀ i, IsIntegral O (M.charpoly.coeff i)) : IsIntegral O M := by
  obtain ⟨q, hq, -, hmonic⟩ :=
    lifts_and_natDegree_eq_and_monic (p := M.charpoly) (f := algebraMap (integralClosure O A) A)
      ((lifts_iff_coeff_lifts _).mpr fun i ↦ ⟨⟨_, hM i⟩, rfl⟩) M.charpoly_monic
  refine isIntegral_trans (A := integralClosure O A) M ⟨q, hmonic, ?_⟩
  have := M.aeval_self_charpoly
  rw [← hq, aeval_map_algebraMap, aeval_def] at this
  exact this

/-- A matrix is integral exactly when the coefficients of its characteristic polynomial
are integral. -/
theorem isIntegral_iff_isIntegral_charpoly_coeff {M : Matrix n n A} :
    IsIntegral O M ↔ ∀ i, IsIntegral O (M.charpoly.coeff i) :=
  ⟨M.isIntegral_charpoly_coeff, M.isIntegral_of_isIntegral_charpoly_coeff⟩

/-- The inverse of a matrix is integral if the coefficients of the characteristic polynomial and the
determinant of the inverse are integral. If the matrix is not invertible, then `M⁻¹ = 0`. -/
theorem isIntegral_inv_of_isIntegral_charpoly_coeff (M : Matrix n n A)
    (hM : ∀ i, IsIntegral O (M.charpoly.coeff i)) (hdet : IsIntegral O M⁻¹.det) :
    IsIntegral O M⁻¹ := by
  by_cases hM' : IsUnit M
  swap
  · rw [nonsing_inv_apply_not_isUnit _ (mt M.isUnit_iff_isUnit_det.mpr hM')]
    exact isIntegral_zero
  refine M⁻¹.isIntegral_of_isIntegral_charpoly_coeff fun i ↦ ?_
  have hC : (-1 : A[X]) ^ Fintype.card n * C M⁻¹.det = C ((-1) ^ Fintype.card n * M⁻¹.det) := by
    simp
  rw [charpoly_inv M hM', ← reverse_charpoly, ← det_nonsing_inv, hC, coeff_C_mul, coeff_reverse]
  exact ((isIntegral_one.neg.pow _).mul hdet).mul (hM _)

end Matrix
