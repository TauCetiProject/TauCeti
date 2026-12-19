/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The oscillator action of Kronecker factors

On polynomials in matrix entries, the oscillator action of `A ⊗ 1` is a sum
over columns, and that of `1 ⊗ B` is a sum over rows. These formulas compute
the infinitesimal row and column actions without expanding matrix units.
The parity of the variables is arbitrary.
-/

public noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti

variable {K R C : Type*} [CommRing K] [Fintype R] [Fintype C]
  [DecidableEq R] [DecidableEq C] (p : R × C → Prop) [DecidablePred p]

/-- The oscillator action of `A ⊗ 1` sums the same row operator over all columns. -/
theorem oscillatorHom_kronecker_one_apply (A : Matrix R R K) (P : MvPolynomial (R × C) K) :
    oscillatorHom K p (A ⊗ₖ (1 : Matrix C C K)) P =
      ∑ a, ∑ b, ∑ c, A a b • (oscRaise K p (a, c) (oscLower K p (b, c) P)) := by
  simp only [oscillatorHom_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- The oscillator action of `1 ⊗ B` sums the same column operator over all rows. -/
theorem oscillatorHom_one_kronecker_apply (B : Matrix C C K) (P : MvPolynomial (R × C) K) :
    oscillatorHom K p ((1 : Matrix R R K) ⊗ₖ B) P =
      ∑ a, ∑ b, ∑ r, B a b • (oscRaise K p (r, a) (oscLower K p (r, b) P)) := by
  simp only [oscillatorHom_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  have collapse (r : R) (a : C) :
      (∑ r' : R, ∑ b : C, if r = r' then
        B a b • oscRaise K p (r, a) (oscLower K p (r', b) P) else 0) =
      ∑ b : C, B a b • oscRaise K p (r, a) (oscLower K p (r, b) P) := by
    rw [Finset.sum_comm]
    simp
  simp_rw [collapse]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

end TauCeti
