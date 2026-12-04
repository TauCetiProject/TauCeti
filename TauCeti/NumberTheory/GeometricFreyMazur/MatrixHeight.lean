/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Normed

/-!
# Entrywise matrix height in dimension two

Using the scoped norm from `Mathlib.Analysis.Matrix.Normed`, the result
`Matrix.norm_mul_le_two_mul_fin_two` applies `Matrix.norm_mul_apply_le_of_le` to an inner index
of size two. The result `Matrix.norm_inv_eq_norm_of_det_eq_one_fin_two` uses the adjugate formula
from `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`.
These specialize to the real matrix height of Bakker–Tsimerman (2016, §3.3).
-/

public section

open scoped Matrix.Norms.Elementwise

namespace Matrix

/-- With the entrywise supremum norm, a product with inner index `Fin 2` has norm at most
twice the product of the norms. Over `ℝ` the factor two is attained by all-ones matrices. -/
theorem norm_mul_le_two_mul_fin_two {m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalSeminormedRing R] (M : Matrix m (Fin 2) R) (N : Matrix (Fin 2) n R) :
    ‖M * N‖ ≤ 2 * ‖M‖ * ‖N‖ := by
  have hnonneg : 0 ≤ 2 * ‖M‖ * ‖N‖ := by positivity
  refine (norm_le_iff (A := M * N) hnonneg).2 fun i j ↦ ?_
  have hentry : ‖(M * N) i j‖ ≤ Fintype.card (Fin 2) * (‖M‖ * ‖N‖) :=
    norm_mul_apply_le_of_le M N i j (fun _ ↦ M.norm_apply_le_norm) (fun _ ↦ N.norm_apply_le_norm)
  simpa only [Fintype.card_fin, Nat.cast_ofNat, mul_assoc] using hentry

/-- A `Fin 2` square matrix with determinant one has the same entrywise supremum norm
as its inverse. -/
theorem norm_inv_eq_norm_of_det_eq_one_fin_two {R : Type*} [SeminormedCommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : M.det = 1) : ‖M⁻¹‖ = ‖M‖ := by
  have hinv : M⁻¹ = M.adjugate :=
    (inv_def M).trans (by rw [hM, Ring.inverse_one, one_smul])
  rw [hinv]
  have hadj_le (A : Matrix (Fin 2) (Fin 2) R) : ‖A.adjugate‖ ≤ ‖A‖ := by
    refine (norm_le_iff (A := A.adjugate) (norm_nonneg A)).2 ?_
    rw [adjugate_fin_two A]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    all_goals
      simp only [of_apply, cons_val_zero, cons_val_one, norm_neg]
      exact A.norm_apply_le_norm
  have hadj_adj : M.adjugate.adjugate = M := by
    rw [adjugate_adjugate' M, hM, one_pow, one_smul]
  refine le_antisymm (hadj_le M) ?_
  calc
    ‖M‖ = ‖M.adjugate.adjugate‖ := congrArg norm hadj_adj.symm
    _ ≤ ‖M.adjugate‖ := hadj_le M.adjugate

end Matrix
