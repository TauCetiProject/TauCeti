/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.RandomColouring

/-!
# Sharpness of the random colouring bound

The matrix whose rows are all sign vectors of length `n` has discrepancy `n`: a colouring agrees
with one of the rows. The random colouring bound gives `√(2 n (n + 1) log 2)` for it, so the
constant `2` in that bound cannot be replaced by a constant below `1 / log 2`. The hypothesis on the
squared row norms cannot be dropped, as the matrix `[1]` shows.
-/

open Finset Real

public section

namespace TauCeti.RandomColouringChecks

/-- The matrix of all sign vectors of length `n` has discrepancy `n`. -/
theorem discrepancy_signVectors (n : ℕ) :
    (Matrix.of fun (y : Fin n → ℤˣ) j ↦ ((y j : ℤ) : ℝ)).discrepancy = n := by
  refine le_antisymm ((Matrix.discrepancy_le_iff _ n.cast_nonneg).2 ⟨1, fun y ↦ ?_⟩)
    ((Matrix.le_discrepancy_iff _).2 fun x ↦ ⟨x, ?_⟩)
  · refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    simp [abs_unit_intCast]
  · have h (j : Fin n) : ((x j : ℤ) : ℝ) * ((x j : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    simp [h]

/-- If the random colouring bound holds with a constant `c` in place of `2`, then
`1 / log 2 ≤ c`. -/
theorem one_div_log_two_le_of_forall_discrepancy_le_sqrt {c : ℝ}
    (h : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (s : ℝ), (∀ i, ∑ j, A i j ^ 2 ≤ s) →
      A.discrepancy ≤ √(c * s * log (2 * m))) :
    1 / log 2 ≤ c := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  -- The sign vectors of length `n + 1` give `n + 1 ≤ c * (n + 2) * log 2`.
  have key (n : ℕ) : (n + 1 : ℝ) ≤ c * log 2 * (n + 2) := by
    let e := Fintype.equivFin (Fin (n + 1) → ℤˣ)
    let A := Matrix.of fun (y : Fin (n + 1) → ℤˣ) j ↦ ((y j : ℤ) : ℝ)
    have hsq (y : Fin (n + 1) → ℤˣ) (j : Fin (n + 1)) : ((y j : ℤ) : ℝ) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    have hA := h _ _ (A.submatrix e.symm (Equiv.refl _)) (n + 1) fun i ↦ by simp [A, hsq]
    rw [Matrix.discrepancy_submatrix_equiv, discrepancy_signVectors] at hA
    have hcard : log (2 * (Fintype.card (Fin (n + 1) → ℤˣ) : ℝ)) = (n + 2) * log 2 := by
      rw [Fintype.card_pi_const, Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_succ', log_pow]
      push_cast
      ring
    rw [hcard, Real.le_sqrt' (by positivity)] at hA
    push_cast at hA
    have hn : (0 : ℝ) < n + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ hn
    linarith
  -- If `c * log 2 < 1`, this fails for large `n`.
  rw [div_le_iff₀ hlog]
  by_contra! hc
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - c * log 2))
  rw [div_lt_iff₀ (sub_pos.2 hc)] at hn
  linarith [key n]

-- The hypothesis on `s` cannot be dropped: `[1]` has discrepancy `1`, and the bound at `s = 0`
-- is `0`.
example : ¬ (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)).discrepancy ≤
    √(2 * 0 * log (2 * Fintype.card (Fin 1))) := by
  simp

end TauCeti.RandomColouringChecks

end
