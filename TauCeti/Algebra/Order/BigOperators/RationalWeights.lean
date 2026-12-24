/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Positive rational weights

Finitely many nonnegative weights with sum `1` in an Archimedean ordered field are approximated by
*positive* rational weights with sum `1`, which lose at most a small proportion of each weight.
Weights equal to `0` become positive.
-/

public section

namespace TauCeti

/-- Nonnegative weights `c` with sum `1` have positive rational approximations `w` with sum `1`
and `(1 - ε) * c x ≤ w x` for every `x`. -/
theorem exists_rat_weights_of_sum_eq_one {α K : Type*} [Fintype α] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {c : α → K} (hc : ∀ x, 0 ≤ c x) (hc1 : ∑ x, c x = 1)
    {ε : K} (hε : 0 < ε) :
    ∃ w : α → ℚ, (∀ x, 0 < w x) ∧ ∑ x, w x = 1 ∧ ∀ x, (1 - ε) * c x ≤ w x := by
  have : Nonempty α :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (hc1.trans_ne one_ne_zero))
  -- Increase each weight to a rational number, by less than `ε / card α`, and normalize.
  have hδ : 0 < ε / Fintype.card α := by positivity
  choose q hq hq' using fun x ↦ exists_rat_btwn (lt_add_of_pos_right (c x) hδ)
  have hq0 (x : α) : 0 < q x := by exact_mod_cast (hc x).trans_lt (hq x)
  have hS0 : 0 < ∑ x, q x := Finset.sum_pos (fun x _ ↦ hq0 x) Finset.univ_nonempty
  have hS : ((∑ x, q x : ℚ) : K) ≤ 1 + ε := by
    calc ((∑ x, q x : ℚ) : K) ≤ ∑ x, (c x + ε / Fintype.card α) := by
          rw [Rat.cast_sum]
          exact Finset.sum_le_sum fun x _ ↦ (hq' x).le
      _ = 1 + ε := by
          rw [Finset.sum_add_distrib, hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun x ↦ q x / ∑ y, q y, fun x ↦ div_pos (hq0 x) hS0, ?_, fun x ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hS0.ne']
  · have hS0' : (0 : K) < (∑ x, q x : ℚ) := by exact_mod_cast hS0
    rw [Rat.cast_div, le_div_iff₀ hS0']
    rcases le_total ε 1 with h | h
    · calc (1 - ε) * c x * (∑ y, q y : ℚ) ≤ (1 - ε) * c x * (1 + ε) :=
            mul_le_mul_of_nonneg_left hS (mul_nonneg (sub_nonneg.2 h) (hc x))
        _ = c x - ε ^ 2 * c x := by ring
        _ ≤ c x := sub_le_self _ (mul_nonneg (sq_nonneg ε) (hc x))
        _ ≤ q x := (hq x).le
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
        (hc x)) hS0'.le).trans (by exact_mod_cast (hq0 x).le)

end TauCeti
