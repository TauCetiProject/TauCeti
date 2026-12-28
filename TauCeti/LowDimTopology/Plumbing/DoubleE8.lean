/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
public import TauCeti.LowDimTopology.Plumbing.DisjointSum
public import TauCeti.LowDimTopology.Plumbing.E8
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Cartan.EChainOrder
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The marked double E₈ intersection form

Reversing the sign of two disjoint copies of the negative E₈ plumbing gives an even,
unimodular, positive definite integral form of rank sixteen. Parity distinguishes this
marked form from the rank-sixteen unit diagonal. Over the rationals its inertia indices
are sixteen, zero and zero.

## References

* J.-P. Serre, *A Course in Arithmetic* (1973), Chapter V, §§1.3.7, 1.4.1 and 1.4.3,
  pp. 50–51, for the definite standard lattice, even unimodular lattices and their E₈
  example. The doubled form here is the orthogonal sum of two copies of that example.
-/

public section

namespace TauCeti

open PlumbingGraph Matrix

/-- Two copies of the native negative plumbing, with independent original core labels. -/
def doubleE8Plumbing : PlumbingGraph (Fin 8 ⊕ Fin 8) :=
  e8Plumbing.disjointSum e8Plumbing

/-- The two marked negative E₈ graphs form a disjoint sum. -/
theorem doubleE8Plumbing_eq_disjointSum :
    doubleE8Plumbing = e8Plumbing.disjointSum e8Plumbing := by
  unfold doubleE8Plumbing
  rfl

/-- The matrix after sign reversal of both marked negative blocks. -/
def positiveDoubleE8Matrix : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℤ :=
  -doubleE8Plumbing.intersectionMatrix

/-- The positive matrix is the negative of the double plumbing's intersection matrix. -/
theorem positiveDoubleE8Matrix_eq_neg_intersectionMatrix :
    positiveDoubleE8Matrix = -doubleE8Plumbing.intersectionMatrix := by
  unfold positiveDoubleE8Matrix
  rfl

/-- The integral pairing after sign reversal. -/
noncomputable def positiveDoubleE8Form : LinearMap.BilinForm ℤ ((Fin 8 ⊕ Fin 8) → ℤ) :=
  -doubleE8Plumbing.intersectionForm

/-- The positive integral form is the negative of the double plumbing's intersection form. -/
theorem positiveDoubleE8Form_eq_neg_intersectionForm :
    positiveDoubleE8Form = -doubleE8Plumbing.intersectionForm := by
  unfold positiveDoubleE8Form
  rfl

/-- The two marked positive E₈ blocks, with all cross entries zero. -/
theorem positiveDoubleE8Matrix_eq_fromBlocks :
    positiveDoubleE8Matrix =
      Matrix.fromBlocks (-e8Plumbing.intersectionMatrix) 0 0 (-e8Plumbing.intersectionMatrix) := by
  simp only [positiveDoubleE8Matrix_eq_neg_intersectionMatrix, doubleE8Plumbing_eq_disjointSum,
    intersectionMatrix_disjointSum, Matrix.fromBlocks_neg, neg_zero]

/-- The reversed pairing is the sum of the two reversed original pairings. -/
theorem positiveDoubleE8Form_apply (x y : (Fin 8 ⊕ Fin 8) → ℤ) :
    positiveDoubleE8Form x y =
      -e8Plumbing.intersectionForm (x ∘ Sum.inl) (y ∘ Sum.inl) -
        e8Plumbing.intersectionForm (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [positiveDoubleE8Form_eq_neg_intersectionForm, LinearMap.neg_apply,
    doubleE8Plumbing_eq_disjointSum, intersectionForm_disjointSum, neg_add_rev, sub_eq_add_neg,
    add_comm]

/-- The native double negative plumbing is negative definite. -/
theorem doubleE8Plumbing_isNegativeDefinite : doubleE8Plumbing.IsNegativeDefinite := by
  rw [doubleE8Plumbing_eq_disjointSum]
  exact e8Plumbing_isNegativeDefinite.disjointSum e8Plumbing_isNegativeDefinite

/-- Positivity of the actual marked orientation-reversed matrix. -/
theorem positiveDoubleE8Matrix_posDef : positiveDoubleE8Matrix.PosDef := by
  rw [positiveDoubleE8Matrix_eq_neg_intersectionMatrix]
  exact doubleE8Plumbing.isNegativeDefinite_iff.mp doubleE8Plumbing_isNegativeDefinite

/-- The marked double positive matrix has determinant one. -/
theorem positiveDoubleE8Matrix_det : positiveDoubleE8Matrix.det = 1 := by
  have h : -e8Plumbing.intersectionMatrix =
      (CartanMatrix.E 8).submatrix (CartanMatrix.eChainEquiv 8) (CartanMatrix.eChainEquiv 8) := by
    ext i j
    rw [Matrix.submatrix_apply, CartanMatrix.E_eChainEquiv_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [CartanMatrix.eChain_apply, intersectionMatrix_apply,
        e8Plumbing_weight, e8Plumbing_adj]
  rw [positiveDoubleE8Matrix_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁, h,
    Matrix.det_submatrix_equiv_self, CartanMatrix.E₈_det, one_mul]

/-- The positive integral form is precisely the bilinear form of its marked matrix. -/
theorem positiveDoubleE8Form_eq_toBilin :
    positiveDoubleE8Form = Matrix.toBilin' positiveDoubleE8Matrix := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [positiveDoubleE8Form_eq_neg_intersectionForm, LinearMap.neg_apply]
  rw [intersectionForm_apply, Matrix.toBilin'_apply]
  simp only [positiveDoubleE8Matrix_eq_neg_intersectionMatrix, Matrix.neg_apply, mul_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- Unimodularity as a perfect pairing on the integral coordinate module. -/
theorem positiveDoubleE8Form_isPerfPair : positiveDoubleE8Form.IsPerfPair := by
  rw [positiveDoubleE8Form_eq_toBilin, Matrix.isPerfPair_toBilin'_iff,
    Matrix.isUnit_iff_isUnit_det, positiveDoubleE8Matrix_det]
  exact isUnit_one

/-- Every integral self-pairing of the doubled positive form is even. -/
theorem positiveDoubleE8Form_even (x : (Fin 8 ⊕ Fin 8) → ℤ) :
    2 ∣ positiveDoubleE8Form x x := by
  rw [positiveDoubleE8Form_apply]
  exact dvd_sub (dvd_neg.mpr (e8Plumbing_intersectionForm_even _))
    (e8Plumbing_intersectionForm_even _)

/-- The underlying integral module has rank sixteen. -/
theorem positiveDoubleE8Form_finrank_domain : Module.finrank ℤ ((Fin 8 ⊕ Fin 8) → ℤ) = 16 := by
  simp

/-- The rational scalar extension of the marked positive form, written as a quadratic form. -/
noncomputable def positiveDoubleE8QuadraticForm : QuadraticForm ℚ ((Fin 8 ⊕ Fin 8) → ℚ) :=
  (positiveDoubleE8Matrix.map (Int.cast : ℤ → ℚ)).toQuadraticForm'

/-- The rational form is obtained by casting the entries of the marked integral matrix. -/
theorem positiveDoubleE8QuadraticForm_eq_toQuadraticForm :
    positiveDoubleE8QuadraticForm =
      (positiveDoubleE8Matrix.map (Int.cast : ℤ → ℚ)).toQuadraticForm' := by
  unfold positiveDoubleE8QuadraticForm
  rfl

/-- Positivity persists on the actual rational scalar extension of the marked matrix. -/
theorem positiveDoubleE8QuadraticForm_posDef : positiveDoubleE8QuadraticForm.PosDef := by
  rw [positiveDoubleE8QuadraticForm_eq_toQuadraticForm]
  apply Matrix.PosDef.toQuadraticForm'
  exact (Matrix.posDef_map_intCast_iff (K := ℚ)).mpr positiveDoubleE8Matrix_posDef

/-- The positive, negative and null indices of the marked form are sixteen, zero and zero. -/
theorem positiveDoubleE8Form_inertia :
    sigPos positiveDoubleE8QuadraticForm = 16 ∧ sigNeg positiveDoubleE8QuadraticForm = 0 ∧
      Module.finrank ℚ positiveDoubleE8QuadraticForm.radical = 0 := by
  rw [QuadraticForm.sigPos_eq_finrank_of_posDef positiveDoubleE8QuadraticForm_posDef,
    QuadraticForm.sigNeg_eq_zero_of_posDef positiveDoubleE8QuadraticForm_posDef,
    positiveDoubleE8QuadraticForm_posDef.anisotropic.radical_eq_bot]
  simp

/-- The positive double E₈ form is not integrally isometric to the rank-sixteen unit diagonal. -/
theorem positiveDoubleE8Form_not_unitDiagonal :
    ¬ ∃ e : ((Fin 8 ⊕ Fin 8) → ℤ) ≃ₗ[ℤ] (Fin 16 → ℤ),
      ∀ x y, positiveDoubleE8Form x y = dotProduct (e x) (e y) := by
  rintro ⟨e, he⟩
  have h := positiveDoubleE8Form_even (e.symm (Pi.single 0 1))
  rw [he, e.apply_symm_apply] at h
  norm_num [dotProduct, Pi.single_apply] at h

end TauCeti
