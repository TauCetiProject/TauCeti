/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Squarefree.Decomposition

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Examples: squarefree decompositions over `ℚ`

The squarefree factors of `f = 3 (X - 1)³ (X + 2)² (X² + 1)` over `ℚ` are
`g₁ = X² + 1`, `g₂ = X + 2`, `g₃ = X - 1` and `gᵢ = 1` for `i ≥ 4`. They are read off the
factorization by the uniqueness of the squarefree decomposition, whose hypotheses are checked
here: the three factors are monic, irreducible (so squarefree) and pairwise coprime. A nonzero
constant has only trivial squarefree factors.
-/

public section

open Polynomial

namespace TauCeti.Examples

/-- The factors `X² + 1`, `X + 2`, `X - 1` of `3 (X - 1)³ (X + 2)² (X² + 1)`, indexed by their
multiplicities, and `1` at every other index. -/
private noncomputable def factor : ℕ → ℚ[X]
  | 1 => X ^ 2 + 1
  | 2 => X + 2
  | 3 => X - 1
  | _ => 1

/-- `X² + 1` has no rational root, so it is irreducible over `ℚ`. -/
private theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
  have := (mem_roots'.mp hx).2
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at this
  nlinarith [sq_nonneg x]

/-- The squarefree factors of `3 (X - 1)³ (X + 2)² (X² + 1)` of positive index are given by
`factor`, by the uniqueness of the squarefree decomposition: the three factors are monic,
squarefree and pairwise coprime, with explicit Bézout identities. -/
private theorem squarefreeFactor_example {i : ℕ} (hi : 1 ≤ i) :
    squarefreeFactor (C 3 * (X - 1) ^ 3 * (X + 2) ^ 2 * (X ^ 2 + 1) : ℚ[X]) i =
      if i ≤ 3 then factor i else 1 := by
  have hhalf : C (1 / 2 : ℚ) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  have hthird : C (1 / 3 : ℚ) * 3 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  have hfifth : C (1 / 5 : ℚ) * 5 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  refine squarefreeFactor_eq_of_C_mul_prod_pow_eq (c := 3) (by norm_num) (fun j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj k hk hjk ↦ ?_) ?_ hi
  · obtain ⟨h1, h3⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> simp only [factor] <;> monicity!
  · obtain ⟨h1, h3⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> simp only [factor]
    · exact irreducible_X_sq_add_one.squarefree
    · simpa [map_ofNat] using (irreducible_X_sub_C (-2 : ℚ)).squarefree
    · simpa using (irreducible_X_sub_C (1 : ℚ)).squarefree
  · obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hk1, hk3⟩ := Finset.mem_Icc.mp hk
    interval_cases j <;> interval_cases k <;> simp only [factor] <;> first
      | exact absurd rfl hjk
      | exact ⟨C (1 / 5), -C (1 / 5) * (X - 2), by linear_combination hfifth⟩
      | exact ⟨C (1 / 2), -C (1 / 2) * (X + 1), by linear_combination hhalf⟩
      | exact ⟨-C (1 / 5) * (X - 2), C (1 / 5), by linear_combination hfifth⟩
      | exact ⟨-C (1 / 3), C (1 / 3), by linear_combination hthird⟩
      | exact ⟨-C (1 / 2) * (X + 1), C (1 / 2), by linear_combination hhalf⟩
      | exact ⟨C (1 / 3), -C (1 / 3), by linear_combination hthird⟩
  · rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    norm_num [factor]
    ring

/-- The squarefree factors of `3 (X - 1)³ (X + 2)² (X² + 1)` over `ℚ` are `X² + 1`, `X + 2`,
`X - 1`, and then `1`. -/
theorem squarefreeFactor_C_three_mul_X_sub_one_pow_three :
    squarefreeFactor (C 3 * (X - 1) ^ 3 * (X + 2) ^ 2 * (X ^ 2 + 1) : ℚ[X]) 1 = X ^ 2 + 1 ∧
      squarefreeFactor (C 3 * (X - 1) ^ 3 * (X + 2) ^ 2 * (X ^ 2 + 1) : ℚ[X]) 2 = X + 2 ∧
      squarefreeFactor (C 3 * (X - 1) ^ 3 * (X + 2) ^ 2 * (X ^ 2 + 1) : ℚ[X]) 3 = X - 1 ∧
      squarefreeFactor (C 3 * (X - 1) ^ 3 * (X + 2) ^ 2 * (X ^ 2 + 1) : ℚ[X]) 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [squarefreeFactor_example (by norm_num)] <;> simp [factor]

/-- A nonzero constant has only trivial squarefree factors. -/
example (i : ℕ) : squarefreeFactor (C 5 : ℚ[X]) i = 1 :=
  squarefreeFactor_eq_one (by rw [natDegree_C]; omega)

end TauCeti.Examples
