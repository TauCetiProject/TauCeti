/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic

/-!
# Contiguous relations between the Padé numerators of the exponential

Let `p_km` be the numerator of the `[k/m]` Padé approximant of `eᶻ`. Neighbouring entries of the
Padé table are related by identities with rational coefficients, for instance

`p_{k+1,m}(z) = p_{k,m+1}(z) + z / (k + m + 1) p_{k,m}(z)`.

The numerators on a descending diagonal satisfy a three-term recurrence. On the main diagonal it is
`p_{n+2,n+2}(z) = p_{n+1,n+1}(z) + z² / (4 (2n + 1) (2n + 3)) p_{n,n}(z)`. The corresponding
relations between the denominators follow from `q_km(z) = p_mk(-z)`.

## Main results

* `TauCeti.padeNum_succ_left`, `TauCeti.padeNum_succ_succ`,
  `TauCeti.padeNum_succ_succ_eq_sub`: the relations between `p_{k,m}` and two of `p_{k+1,m}`,
  `p_{k,m+1}` and `p_{k+1,m+1}`.
* `TauCeti.padeNum_add_two_add_two`: the recurrence on a descending diagonal.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996.
-/

public section

open Polynomial

namespace TauCeti

/-- The coefficient of `X^i` in `p_{i+r,m}`, without subtraction of indices. -/
private theorem coeff_padeNum_add_left (i r m : ℕ) :
    (padeNum (i + r) m).coeff i = ((r + m).factorial * (i + r).factorial : ℂ) /
      ((i + r + m).factorial * r.factorial * i.factorial) := by
  rw [coeff_padeNum, ite_eq_left (Nat.le_add_right i r), Nat.add_sub_cancel_left, add_assoc i r m,
    Nat.add_sub_cancel_left]

/-- The coefficients of `p_km` beyond `k` vanish. -/
private theorem coeff_padeNum_of_lt {k i : ℕ} (h : k < i) (m : ℕ) : (padeNum k m).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_padeNum])

/-- The coefficient of `X^(i+1)` in `p_{k+1,m}` from that of `X^i` in `p_{k,m}`. -/
private theorem mul_coeff_padeNum_succ_left (k m i : ℕ) :
    (i + 1) * (k + m + 1) * (padeNum (k + 1) m).coeff (i + 1) =
      (k + 1) * (padeNum k m).coeff i := by
  rcases lt_or_ge k i with h | h
  · simp [coeff_padeNum_of_lt h, coeff_padeNum_of_lt (Nat.succ_lt_succ h)]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_right_comm i r 1, coeff_padeNum_add_left, coeff_padeNum_add_left,
    show i + 1 + r + m = i + r + m + 1 by ring, add_right_comm i 1 r]
  simp only [Nat.factorial_succ]
  push_cast
  have hN : (i + r + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (i + r + m).succ_ne_zero
  field_simp

/-- The coefficient of `X^(i+1)` in `p_{k,m+1}` from that of `X^i` in `p_{k,m}`. -/
private theorem mul_coeff_padeNum_succ_right (k m i : ℕ) :
    (i + 1) * (k + m + 1) * (padeNum k (m + 1)).coeff (i + 1) =
      (k - i) * (padeNum k m).coeff i := by
  rcases lt_or_ge k i with h | h
  · simp [coeff_padeNum_of_lt h, coeff_padeNum_of_lt (Nat.lt_succ_of_lt h)]
  obtain ⟨_ | r, rfl⟩ := Nat.exists_eq_add_of_le h
  · simp [coeff_padeNum_of_lt (Nat.lt_succ_self _)]
  rw [coeff_padeNum_add_left, show i + (r + 1) = i + 1 + r by ring, coeff_padeNum_add_left,
    show i + 1 + r + (m + 1) = i + 1 + r + m + 1 by ring, show r + (m + 1) = r + 1 + m by ring]
  simp only [Nat.factorial_succ]
  push_cast
  have hN : (i + 1 + r + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (i + 1 + r + m).succ_ne_zero
  field_simp
  ring

/-- The coefficients of `p_{k,m+1}` from those of `p_{k,m}`. -/
private theorem mul_coeff_padeNum_right (k m i : ℕ) :
    (k + m + 1) * (padeNum k (m + 1)).coeff i = (k + m + 1 - i) * (padeNum k m).coeff i := by
  rcases lt_or_ge k i with h | h
  · simp [coeff_padeNum_of_lt h]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [coeff_padeNum_add_left, coeff_padeNum_add_left, ← add_assoc r m 1, ← add_assoc (i + r) m 1]
  simp only [Nat.factorial_succ]
  push_cast
  have hN : (i + r + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (i + r + m).succ_ne_zero
  field_simp
  ring

/-- `p_{k+1,m} = p_{k,m+1} + X / (k + m + 1) p_{k,m}`. -/
theorem padeNum_succ_left (k m : ℕ) :
    padeNum (k + 1) m = padeNum k (m + 1) + C (1 / (k + m + 1) : ℂ) * (X * padeNum k m) := by
  ext i
  rw [coeff_add, coeff_C_mul]
  rcases i with _ | i
  · simp [coeff_zero_eq_eval_zero]
  have hi : (i + 1 : ℂ) ≠ 0 := i.cast_add_one_ne_zero
  have hN : (k + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (k + m).succ_ne_zero
  rw [coeff_X_mul]
  refine mul_left_cancel₀ (mul_ne_zero hi hN) ?_
  have hc : (k + m + 1 : ℂ) * (1 / (k + m + 1)) = 1 := mul_one_div_cancel hN
  linear_combination mul_coeff_padeNum_succ_left k m i - mul_coeff_padeNum_succ_right k m i -
    (i + 1) * (padeNum k m).coeff i * hc

/-- `p_{k+1,m+1} = p_{k,m+1} + (m + 1) / ((k + m + 1) (k + m + 2)) X p_{k,m}`. -/
theorem padeNum_succ_succ (k m : ℕ) :
    padeNum (k + 1) (m + 1) = padeNum k (m + 1) +
      C ((m + 1) / ((k + m + 1) * (k + m + 2)) : ℂ) * (X * padeNum k m) := by
  ext i
  rw [coeff_add, coeff_C_mul]
  rcases i with _ | i
  · simp [coeff_zero_eq_eval_zero]
  have hi : (i + 1 : ℂ) ≠ 0 := i.cast_add_one_ne_zero
  have hN : (k + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (k + m).succ_ne_zero
  have hN' : (k + m + 2 : ℂ) ≠ 0 := by exact_mod_cast (k + m + 1).succ_ne_zero
  have h := mul_coeff_padeNum_succ_left k (m + 1) i
  push_cast at h
  rw [coeff_X_mul]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hi hN) hN') ?_
  have hc := mul_div_cancel₀ (m + 1 : ℂ) (mul_ne_zero hN hN')
  linear_combination (k + m + 1 : ℂ) * h - (k + m + 2 : ℂ) * mul_coeff_padeNum_succ_right k m i +
    (k + 1 : ℂ) * mul_coeff_padeNum_right k m i - (i + 1) * (padeNum k m).coeff i * hc

/-- `p_{k+1,m+1} = p_{k+1,m} - (k + 1) / ((k + m + 1) (k + m + 2)) X p_{k,m}`. -/
theorem padeNum_succ_succ_eq_sub (k m : ℕ) :
    padeNum (k + 1) (m + 1) = padeNum (k + 1) m -
      C ((k + 1) / ((k + m + 1) * (k + m + 2)) : ℂ) * (X * padeNum k m) := by
  have hN : (k + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (k + m).succ_ne_zero
  have hN' : (k + m + 2 : ℂ) ≠ 0 := by exact_mod_cast (k + m + 1).succ_ne_zero
  have hc : ((m + 1) / ((k + m + 1) * (k + m + 2)) : ℂ) =
      1 / (k + m + 1) - (k + 1) / ((k + m + 1) * (k + m + 2)) := by
    field_simp
    ring
  rw [padeNum_succ_succ, padeNum_succ_left k m, hc, C_sub]
  ring

/-- **The recurrence on a descending diagonal of the Padé table**: with `N = k + m + 2`,
`p_{k+2,m+2} = (1 + (m - k) / (N (N + 2)) X) p_{k+1,m+1}
  + (k + 1) (m + 1) / ((N - 1) N² (N + 1)) X² p_{k,m}`. -/
theorem padeNum_add_two_add_two (k m : ℕ) :
    padeNum (k + 2) (m + 2) =
      (1 + C ((m - k) / ((k + m + 2) * (k + m + 4)) : ℂ) * X) * padeNum (k + 1) (m + 1) +
        C ((k + 1) * (m + 1) / ((k + m + 1) * (k + m + 2) ^ 2 * (k + m + 3)) : ℂ) *
          (X ^ 2 * padeNum k m) := by
  have h₁ : (k + m + 1 : ℂ) ≠ 0 := by exact_mod_cast (k + m).succ_ne_zero
  have h₂ : (k + m + 2 : ℂ) ≠ 0 := by exact_mod_cast (k + m + 1).succ_ne_zero
  have h₃ : (k + m + 3 : ℂ) ≠ 0 := by exact_mod_cast (k + m + 2).succ_ne_zero
  have h₄ : (k + m + 4 : ℂ) ≠ 0 := by exact_mod_cast (k + m + 3).succ_ne_zero
  -- `p_{k+2,m+2}` from `p_{k+1,m+2}`, that from `p_{k,m+1}`, and that from `p_{k,m}`
  refine Polynomial.funext fun z ↦ ?_
  have e₁ := congrArg (eval z) (padeNum_succ_succ (k + 1) (m + 1))
  have e₂ := congrArg (eval z) (padeNum_succ_succ_eq_sub k (m + 1))
  have e₃ := congrArg (eval z) (padeNum_succ_succ k m)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, Nat.cast_add,
    Nat.cast_one] at e₁ e₂ e₃ ⊢
  rw [show (k + 1 + (m + 1) + 1 : ℂ) = k + m + 3 by ring,
    show (k + 1 + (m + 1) + 2 : ℂ) = k + m + 4 by ring] at e₁
  rw [show (k + (m + 1) + 1 : ℂ) = k + m + 2 by ring,
    show (k + (m + 1) + 2 : ℂ) = k + m + 3 by ring] at e₂
  rw [e₁, e₂, eq_sub_of_add_eq e₃.symm]
  field_simp
  ring

end TauCeti
