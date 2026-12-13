/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.Analysis.Fourier.LargeSieve.Basic
import TauCeti.Analysis.Normed.Group.AddCircle.Basic

/-!
# The additive large sieve at reduced fractions

The reduced fractions `u / q` with `1 ≤ q ≤ Q` and `u` a unit of `ZMod q` (represented by its
natural value in `[0, q)`) are pairwise `1 / Q ^ 2`-separated in `UnitAddCircle`
(`TauCeti.one_div_mul_le_norm_div_sub_div`). Bombieri's additive large sieve
(`Finset.sum_norm_sum_Ico_fourierChar_sq_le`) with `δ = 1 / Q ^ 2` therefore gives
`∑_{q ≤ Q} ∑_{u ∈ (ZMod q)ˣ} |S(u / q)| ^ 2 ≤ (H + 2 Q ^ 2) ∑_n |a_n| ^ 2` for every exponential
sum `S(t) = ∑_{M ≤ n < M + H} a_n e(n t)`. This is the additive half of the large sieve for
Dirichlet characters.

## Main results

* `TauCeti.sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le`: the inequality above, with the
  moduli `q + 1` indexed by `q ∈ range Q`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 16, §16.1, Theorem 16.1 (with the
  weaker constant `H + 2 Q ^ 2` in place of `H - 1 + Q ^ 2`).
-/

public section

open Finset

namespace TauCeti

/-- **The additive large sieve over reduced residues.** For every integer `M`, natural numbers
`H` and `Q`, and coefficients `a`,
`∑_{1 ≤ q ≤ Q} ∑_{u ∈ (ZMod q)ˣ} |∑_{M ≤ n < M + H} a_n e(n u / q)| ^ 2 ≤`
`(H + 2 Q ^ 2) ∑_{M ≤ n < M + H} |a_n| ^ 2`, where `u / q` uses the natural value of `u` and
the modulus `q + 1` is indexed by `q ∈ range Q`. The modulus `1` contributes its unit at phase
`0`. -/
theorem sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le (Q : ℕ) (M : ℤ) (H : ℕ)
    (a : ℤ → ℂ) :
    ∑ q ∈ range Q, ∑ u : (ZMod (q + 1))ˣ, ‖∑ n ∈ Ico M (M + H), a n *
        (Real.fourierChar ((n : ℝ) * (((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ))) : ℂ)‖ ^ 2 ≤
      ((H : ℝ) + 2 * Q ^ 2) * ∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [range_zero, sum_empty]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hQ' : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  set x : (Σ q : ℕ, (ZMod (q + 1))ˣ) → ℝ :=
    fun i ↦ ((i.2 : ZMod (i.1 + 1)).val : ℝ) / (i.1 + 1 : ℕ)
  calc _ = ∑ i ∈ (range Q).sigma fun q ↦ (univ : Finset (ZMod (q + 1))ˣ),
        ‖∑ n ∈ Ico M (M + H), a n * (Real.fourierChar ((n : ℝ) * x i) : ℂ)‖ ^ 2 :=
        (sum_sigma _ _ _).symm
    _ ≤ ((H : ℝ) + 2 / (1 / Q ^ 2)) * ∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2 :=
        sum_norm_sum_Ico_fourierChar_sq_le _ M H a x (one_div_pos.2 hQ') ?_
    _ = _ := by rw [one_div, div_inv_eq_mul]
  -- Distinct labels `(q, u)` give distinct reduced fractions, whose denominators are at most `Q`.
  rintro ⟨q, u⟩ hi ⟨q', u'⟩ hj hne
  simp only [mem_sigma, mem_range, mem_univ, and_true] at hi hj
  have hle : ((q + 1 : ℕ) : ℝ) * (q' + 1 : ℕ) ≤ (Q : ℝ) ^ 2 := by
    rw [sq]; gcongr <;> exact_mod_cast (by omega : _ ≤ Q)
  refine (one_div_le_one_div_of_le (by positivity) hle).trans
    (one_div_mul_le_norm_div_sub_div (ZMod.val_lt _) (ZMod.val_lt _)
      (ZMod.val_coe_unit_coprime u) (ZMod.val_coe_unit_coprime u') fun h ↦ hne ?_)
  simp only [Prod.mk.injEq, add_left_inj] at h
  obtain ⟨hv, rfl⟩ := h
  rw [Units.ext (ZMod.val_injective _ hv)]

end TauCeti
