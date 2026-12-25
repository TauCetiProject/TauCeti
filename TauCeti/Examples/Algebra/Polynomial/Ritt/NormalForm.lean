/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Polynomial.Ritt.NormalForm
import TauCeti.FieldTheory.RatFunc.Polynomial.Separated

/-!
# Examples for the normal forms of Ritt's second theorem

The first normal form is illustrated for `m = 3`, `n = 2` and, with degrees that are not coprime,
for `m = 4`, `n = 2`; the second for `m = 3`, `n = 2`. A quadruple of the right degrees that does
not solve `G ∘ A = H ∘ B` is not in normal form. The polynomial `Y ^ 3 - X ^ 2` is irreducible by
`Polynomial.irreducible_map_C_sub_C`. Two further examples show that the hypotheses of
`Polynomial.irreducible_map_C_sub_C` (coprime degrees) and of
`Polynomial.exists_eq_X_pow_mul_of_comp_X_pow_eq` (`n` nonzero in the ring) are needed.
-/

open Polynomial TauCeti

/-- `X (X + 1) ^ 2 ∘ X ^ 2 = X ^ 2 ∘ X (X ^ 2 + 1)` is the first normal form with `r = 1`,
`n = 2`, `P = X + 1`. -/
example : IsRittSolution 3 2 (X * (X + 1) ^ 2 : ℚ[X]) (X ^ 2) (X ^ 2) (X * (X ^ 2 + 1)) := by
  convert isRittSolution_X_pow 2 1 (X + C 1 : ℚ[X]) using 1
  · rw [natDegree_X_add_C]
  all_goals simp

/-- `(X ^ 2 + 1) ^ 2 ∘ X ^ 2 = X ^ 2 ∘ (X ^ 4 + 1)` is a first normal form for the degrees `4` and
`2`, which are not coprime. -/
example : IsRittSolution 4 2 ((X ^ 2 + 1) ^ 2 : ℚ[X]) (X ^ 2) (X ^ 2) (X ^ 4 + 1) := by
  convert isRittSolution_X_pow 2 0 (X ^ 2 + C 1 : ℚ[X]) using 1
  · rw [natDegree_X_pow_add_C]
  all_goals simp [← pow_mul]

/-- The second normal form with parameter `1`: `(X ^ 3 - 3 X) ∘ (X ^ 2 - 2)` and
`(X ^ 2 - 2) ∘ (X ^ 3 - 3 X)` agree. -/
example : IsRittSolution 3 2 (X ^ 3 - 3 * X : ℚ[X]) (X ^ 2 - 2) (X ^ 2 - 2) (X ^ 3 - 3 * X) := by
  have h₂ : dickson 1 (1 : ℚ) 2 = X ^ 2 - 2 := by rw [dickson_two]; norm_num
  have h₃ : dickson 1 (1 : ℚ) 3 = X ^ 3 - 3 * X := by
    rw [dickson_add_two, h₂, dickson_one, C_1]
    ring
  have h := isRittSolution_dickson 3 2 (1 : ℚ)
  rwa [one_pow, one_pow, h₂, h₃] at h

/-- `(X ^ 3, X ^ 2 + X, X ^ 2, X ^ 3 + X)` is not in normal form: `X ^ 3 ∘ (X ^ 2 + X)` and
`X ^ 2 ∘ (X ^ 3 + X)` differ at `1`. -/
example : ¬IsRittSolution 3 2 (X ^ 3 : ℚ[X]) (X ^ 2 + X) (X ^ 2) (X ^ 3 + X) := fun h ↦ by
  have := congrArg (eval 1) h.comp_eq
  norm_num at this

/-- `Y ^ 3 - X ^ 2` is irreducible over `ℚ[X]`, as the degrees `3` and `2` are coprime. -/
example : Irreducible ((X ^ 3 : ℚ[X]).map C - C (X ^ 2)) :=
  irreducible_map_C_sub_C (by rw [natDegree_X_pow, natDegree_X_pow]; decide)

/-- Coprimality is needed for the irreducibility of `G(Y) - H(X)`:
`Y ^ 2 - X ^ 2 = (Y - X) (Y + X)`. -/
example : ¬Irreducible ((X ^ 2 : ℚ[X]).map C - C (X ^ 2)) := fun h ↦ by
  have hfac : (X ^ 2 : ℚ[X]).map C - C (X ^ 2) = (X - C X) * (X + C X) := by
    simp only [Polynomial.map_pow, map_X, C_pow]
    ring
  rcases h.isUnit_or_isUnit hfac with h | h
  · exact not_isUnit_X_sub_C _ h
  · simpa using natDegree_eq_zero_of_isUnit h

/-- In characteristic `2`, `(X + 1) ∘ X ^ 2 = X ^ 2 ∘ (X + 1)`, but `X + 1` is not `X ^ r` times a
polynomial in `X ^ 2`. -/
example : (X + 1 : (ZMod 2)[X]).comp (X ^ 2) = (X ^ 2).comp (X + 1) ∧
    ¬∃ (r : ℕ) (P : (ZMod 2)[X]), X + 1 = X ^ r * P.comp (X ^ 2) := by
  constructor
  · simp [CharTwo.add_sq]
  rintro ⟨r, P, h⟩
  have h₀ := congrArg (fun p ↦ p.coeff 0) h
  have h₁ := congrArg (fun p ↦ p.coeff 1) h
  rw [← expand_eq_comp_X_pow] at h₀ h₁
  rcases r with _ | r
  · simp [coeff_expand, coeff_one] at h₁
  · simp [pow_succ'] at h₀
