/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Mobius
import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Exponential bounds on noncrossing Möbius coefficients and moment–cumulant sums

The blockwise Catalan formula bounds `‖μ(⊥, π)‖` by `4 ^ |s|`. Kreweras duality gives
the same bound for `‖μ(π, ⊤)‖`. Together with Catalan enumeration, these estimates control
the growth of free cumulants obtained by Möbius inversion. Conversely, Catalan enumeration alone
bounds the moments obtained from the moment–cumulant formula: if `‖c k‖ ≤ C ^ k` for `k ≥ 1`, then
`‖∑_{π ∈ NC(n)} ∏_{B ∈ π} c #B‖ ≤ (4 C) ^ n`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 10.
-/

public section

open Finset IncidenceAlgebra

namespace TauCeti.NoncrossingPartition

variable {α R : Type*} [LinearOrder α] [NormedCommRing R] [NormOneClass R] {s : Finset α}

/-- A lower-interval Möbius coefficient of `NC(s)` is bounded exponentially in `|s|`. -/
theorem norm_mu_bot_le (π : NoncrossingPartition s) : ‖mu R ⊥ π‖ ≤ (4 : ℝ) ^ #s := by
  rw [mu_bot_eq_prod]
  calc
    ‖∏ B ∈ π.val.parts, (-1 : R) ^ (#B - 1) * catalan (#B - 1)‖
        ≤ ∏ B ∈ π.val.parts, (4 : ℝ) ^ #B := by
      refine (Finset.norm_prod_le _ _).trans
        (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun B _ => ?_)
      calc
        ‖(-1 : R) ^ (#B - 1) * catalan (#B - 1)‖ ≤ (catalan (#B - 1) : ℝ) := by
          have hsign : ‖(-1 : R) ^ (#B - 1)‖ ≤ 1 := by
            simp
          have hcast : ‖(catalan (#B - 1) : R)‖ ≤ (catalan (#B - 1) : ℝ) := by
            simpa using (Nat.norm_cast_le (α := R) (catalan (#B - 1)))
          exact (norm_mul_le _ _).trans
            ((mul_le_mul hsign hcast (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        _ ≤ (4 : ℝ) ^ (#B - 1) := by exact_mod_cast Nat.catalan_le_four_pow (#B - 1)
        _ ≤ (4 : ℝ) ^ #B := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ = (4 : ℝ) ^ #s := by rw [prod_pow_eq_pow_sum, π.val.sum_card_parts]

/-- An upper-interval Möbius coefficient of `NC(n)` satisfies the same exponential bound. -/
theorem norm_mu_top_le {n : ℕ} (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ‖mu R π ⊤‖ ≤ (4 : ℝ) ^ n := by
  rw [mu_top_eq_mu_bot_kreweras]
  simpa using norm_mu_bot_le (R := R) (kreweras π)

/-- **Growth of moment–cumulant sums.** If `‖c k‖ ≤ C ^ k` for every `k ≥ 1`, then the total
weight of the moment–cumulant formula satisfies
`‖∑_{π ∈ NC(n)} ∏_{B ∈ π} c #B‖ ≤ (4 * C) ^ n`. -/
theorem norm_sum_prod_le {c : ℕ → R} {C : ℝ} (hc : ∀ k, k ≠ 0 → ‖c k‖ ≤ C ^ k) (n : ℕ) :
    ‖∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, c #B‖ ≤
      (4 * C) ^ n := by
  have hCn : 0 ≤ C ^ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact zero_le_one.trans_eq (pow_zero C).symm
    · exact (norm_nonneg _).trans (hc n hn)
  have hterm (π : NoncrossingPartition (univ : Finset (Fin n))) :
      ‖∏ B ∈ π.val.parts, c #B‖ ≤ C ^ n := by
    calc ‖∏ B ∈ π.val.parts, c #B‖ ≤ ∏ B ∈ π.val.parts, C ^ #B :=
          (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun B hB =>
            hc _ (π.val.nonempty_of_mem_parts hB).card_ne_zero)
      _ = C ^ n := by
          rw [prod_pow_eq_pow_sum, π.val.sum_card_parts, card_univ, Fintype.card_fin]
  calc _ ≤ ∑ _π : NoncrossingPartition (univ : Finset (Fin n)), C ^ n :=
        (norm_sum_le _ _).trans (sum_le_sum fun π _ => hterm π)
    _ = (catalan n : ℝ) * C ^ n := by
        rw [sum_const, card_univ, card_fin_eq_catalan, nsmul_eq_mul]
    _ ≤ 4 ^ n * C ^ n := by
        gcongr
        exact_mod_cast Nat.catalan_le_four_pow n
    _ = (4 * C) ^ n := (mul_pow _ _ _).symm

end TauCeti.NoncrossingPartition
