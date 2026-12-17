/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.MonoidAlgebra.PointwiseSMul
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

/-!
# Laurent-polynomial action on arbitrary coefficient families

The existing convolution action of a Laurent polynomial on an arbitrary function `ℤ → M`
satisfies the coefficientwise product rule and integration by parts at coefficient `-1`.
Only the scalar polynomial has finite support. The function may have arbitrary support,
and all integer indices are retained. These results use a ring and a module, without
characteristic-zero or commutativity assumptions.

We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work.
This contribution was aided by Muse Spark and Codex.
-/

public section

noncomputable section

open scoped LaurentPolynomial MonoidAlgebra

namespace LaurentPolynomial

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private theorem formal_smul_add_apply (g h : R[T;T⁻¹]) (f : ℤ → M) (n : ℤ) :
    ((g + h) • f) n = (g • f) n + (h • f) n := by
  simp only [AddMonoidAlgebra.smul_apply_addAction, AddMonoidAlgebra.coeff_add,
    vadd_eq_add, sub_eq_add_neg, add_comm]
  change (g.coeff + h.coeff).sum (fun k a ↦ a • f (n - k)) =
    g.coeff.sum (fun k a ↦ a • f (n - k)) + h.coeff.sum (fun k a ↦ a • f (n - k))
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _)
    (fun _ _ _ ↦ add_smul _ _ _)

private theorem formal_smul_C_mul_T_apply (a : R) (k : ℤ) (f : ℤ → M) (n : ℤ) :
    ((C a * T k) • f) n = a • f (n - k) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.smul_apply_addAction,
    AddMonoidAlgebra.coeff_single]
  simp only [vadd_eq_add, sub_eq_add_neg, add_comm]
  change (Finsupp.single k a).sum (fun j b ↦ b • f (n - j)) = a • f (n - k)
  exact Finsupp.sum_single_index (zero_smul R _)

/-- The complete coefficientwise product rule for the action on an arbitrary family. -/
theorem derivative_smul_apply (g : R[T;T⁻¹]) (f : ℤ → M) (n : ℤ) :
    (n + 1) • (g • f) (n + 1) =
      (derivative g • f) n + (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) n := by
  induction g using LaurentPolynomial.induction_on' with
  | add g h hg hh =>
    simp only [map_add, formal_smul_add_apply, smul_add, hg, hh]
    abel
  | C_mul_T k a =>
    simp only [derivative_C_mul_T, formal_smul_C_mul_T_apply]
    have hindex : n - (k - 1) = n + 1 - k := by omega
    have hindex' : n - k + 1 = n + 1 - k := by omega
    rw [hindex, hindex']
    simp only [mul_smul, Int.cast_smul_eq_zsmul]
    have hweight : k + (n + 1 - k) = n + 1 := by omega
    rw [smul_comm (n + 1) a, ← smul_add, ← add_smul, hweight]

/-- Integration by parts for the action, at coefficient `-1`, with arbitrary family support. -/
theorem smul_derivative_neg_one (g : R[T;T⁻¹]) (f : ℤ → M) :
    (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) (-1) = -(derivative g • f) (-1) := by
  have h := derivative_smul_apply g f (-1)
  simp only [neg_add_cancel, zero_smul] at h
  calc
    (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) (-1) =
        -(derivative g • f) (-1) + ((derivative g • f) (-1) +
          (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) (-1)) := by abel
    _ = -(derivative g • f) (-1) + 0 := by rw [← h]
    _ = -(derivative g • f) (-1) := add_zero _

end LaurentPolynomial
