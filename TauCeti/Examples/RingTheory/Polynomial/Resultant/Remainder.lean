/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.Remainder

/-!
# Examples: the simultaneous remainder matrix and its determinant

Explicit simultaneous remainder matrices of two monic polynomials, and their determinants, writing
`q` for `X`. The column `k` of such a matrix holds the coefficients of the remainders of `q ^ k`.
For `(1, q - 1)` the matrix is `[1]`, for `(q - 1, q + 1)` it has rows `[1, 1]` and `[1, -1]`, and
for `(q - 1, q² + q + 1)` it has rows `[1, 1, 1]`, `[1, 0, -1]` and `[0, 1, -1]`. Over `ℤ` the
absolute value of the determinant is that of the resultant, and for the cyclotomic factors `q - 1`
and `q + 1` of `q² - 1` it is `2`.
-/

public section

open Polynomial

namespace TauCeti.Examples

/-- For `(1, q - 1)` the remainder matrix is the one-entry matrix `[1]`. -/
theorem remainderMatrix_one_X_sub_one : remainderMatrix (1 : ℤ[X]) (X - 1) 0 1 = !![1] := by
  have h (p : ℤ[X]) : p %ₘ (X - 1) = C (p.eval 1) := by
    simpa using modByMonic_X_sub_C_eq_C_eval p 1
  ext i k
  refine Fin.addCases (fun j ↦ j.elim0) (fun j ↦ ?_) i
  simp only [remainderMatrix_natAdd, h]
  fin_cases j
  fin_cases k
  simp

/-- For `(q - 1, q + 1)` the remainder matrix has rows `[1, 1]` and `[1, -1]`. -/
theorem remainderMatrix_X_sub_one_X_add_one :
    remainderMatrix (X - 1 : ℤ[X]) (X + 1) 1 1 = !![1, 1; 1, -1] := by
  have h₁ (p : ℤ[X]) : p %ₘ (X - 1) = C (p.eval 1) := by
    simpa using modByMonic_X_sub_C_eq_C_eval p 1
  have h₂ (p : ℤ[X]) : p %ₘ (X + 1) = C (p.eval (-1)) := by
    simpa using modByMonic_X_sub_C_eq_C_eval p (-1)
  ext i k
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [remainderMatrix_castAdd, remainderMatrix_natAdd, h₁, h₂] <;>
    fin_cases j <;> fin_cases k <;> simp

/-- For `(q - 1, q² + q + 1)` the remainder matrix has rows `[1, 1, 1]`, `[1, 0, -1]` and
`[0, 1, -1]`: the remainder of `q²` modulo `q² + q + 1` is `-q - 1`. -/
theorem remainderMatrix_X_sub_one_X_sq_add_X_add_one :
    remainderMatrix (X - 1 : ℤ[X]) (X ^ 2 + X + 1) 1 2 = !![1, 1, 1; 1, 0, -1; 0, 1, -1] := by
  have hm : (X ^ 2 + X + 1 : ℤ[X]).Monic := by monicity!
  have hn : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hdeg {p : ℤ[X]} (hp : p.natDegree ≤ 1) : p.degree < (X ^ 2 + X + 1).degree :=
    degree_lt_degree (by omega)
  have hlt {p : ℤ[X]} (hp : p.natDegree ≤ 1) : p %ₘ (X ^ 2 + X + 1) = p :=
    (modByMonic_eq_self_iff hm).2 (hdeg hp)
  have h₁ (p : ℤ[X]) : p %ₘ (X - 1) = C (p.eval 1) := by
    simpa using modByMonic_X_sub_C_eq_C_eval p 1
  have h₂ : (X ^ 2 : ℤ[X]) %ₘ (X ^ 2 + X + 1) = -X - 1 :=
    (div_modByMonic_unique 1 _ hm ⟨by ring, hdeg (by compute_degree!)⟩).2
  ext i k
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [remainderMatrix_castAdd, remainderMatrix_natAdd, h₁] <;>
    fin_cases j <;> fin_cases k <;> simp [h₂, hlt, coeff_one]

/-- Over `ℤ` the determinant of the remainder matrix of monic `f` and `g` has the absolute value of
the resultant of `f` and `g`. -/
example {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) :
    (remainderMatrix f g f.natDegree g.natDegree).det.natAbs = (f.resultant g).natAbs := by
  rw [det_remainderMatrix hf hg, resultant_comm]
  simp [Int.natAbs_mul]

/-- The remainder matrix for the cyclotomic factors `q - 1` and `q + 1` of `q² - 1` has
determinant `-2`, the resultant of `q + 1` and `q - 1`. -/
example : (remainderMatrix (X - 1 : ℤ[X]) (X + 1) 1 1).det = -2 := by
  have h := det_remainderMatrix (monic_X_sub_C (1 : ℤ)) (monic_X_add_C 1)
  rw [natDegree_X_sub_C, natDegree_X_add_C, map_one] at h
  -- The resultant of `q + 1` against `q - 1` is the value of `q - 1` at `-1`.
  have hX : (X + 1 : ℤ[X]) = X + C 1 := by simp
  rw [h, hX, resultant_X_add_C_left _ _ _ (by compute_degree!)]
  simp

end TauCeti.Examples
