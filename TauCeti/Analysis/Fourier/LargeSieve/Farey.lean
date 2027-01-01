/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.Analysis.Fourier.LargeSieve.Basic
import TauCeti.Analysis.Fourier.LargeSieve.Weighted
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

A fraction `u / q` is moreover at distance at least `1 / (q Q)` from all the others, so Montgomery
and Vaughan's weighted large sieve (`Finset.sum_inv_mul_norm_sum_Ico_fourierChar_sq_le`) gives
`∑_{q ≤ Q} (N + (3 / 2) q Q)⁻¹ ∑_{u ∈ (ZMod q)ˣ} |S(u / q)| ^ 2 ≤ ∑_n |a_n| ^ 2` for sums of
length `N`. These are the weights that the arithmetic large sieve pairs with Montgomery's local
inequality.

## Main results

* `TauCeti.sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le`: the unweighted inequality, with
  the moduli `q + 1` indexed by `q ∈ range Q`.
* `TauCeti.sum_range_inv_mul_sum_units_norm_sum_Ico_fourierChar_sq_le`: the weighted inequality,
  with the same indexing.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 16, §16.1, Theorem 16.1 (with the
  weaker constant `H + 2 Q ^ 2` in place of `H - 1 + Q ^ 2`).
* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134,
  proof of Corollary 1, for the weighted form at the Farey fractions.
-/

public section

open Finset

namespace TauCeti

/-- Distinct labels `⟨q, u⟩ ≠ ⟨q', u'⟩` give reduced fractions `u / (q + 1)` and `u' / (q' + 1)`,
with the natural values of the units, at circular distance at least `1 / ((q + 1) (q' + 1))`. -/
private theorem one_div_mul_le_norm_val_div_sub_val_div {q q' : ℕ} {u : (ZMod (q + 1))ˣ}
    {u' : (ZMod (q' + 1))ˣ} (hne : (⟨q, u⟩ : Σ q : ℕ, (ZMod (q + 1))ˣ) ≠ ⟨q', u'⟩) :
    1 / (((q + 1 : ℕ) : ℝ) * (q' + 1 : ℕ)) ≤
      ‖((((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ) -
        ((u' : ZMod (q' + 1)).val : ℝ) / (q' + 1 : ℕ) : ℝ) : UnitAddCircle)‖ := by
  refine one_div_mul_le_norm_div_sub_div (ZMod.val_lt _) (ZMod.val_lt _)
    (ZMod.val_coe_unit_coprime u) (ZMod.val_coe_unit_coprime u') fun h ↦ hne ?_
  simp only [Prod.mk.injEq, add_left_inj] at h
  obtain ⟨hv, rfl⟩ := h
  rw [Units.ext (ZMod.val_injective _ hv)]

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
  exact (one_div_le_one_div_of_le (by positivity) hle).trans
    (one_div_mul_le_norm_val_div_sub_val_div hne)

/-- **The weighted large sieve at reduced fractions.** For every integer `M`, natural numbers
`N` and `Q`, and coefficients `a`,
`∑_{1 ≤ q ≤ Q} (N + (3 / 2) q Q)⁻¹ ∑_{u ∈ (ZMod q)ˣ} |∑_{M ≤ n < M + N} a_n e(n u / q)| ^ 2 ≤`
`∑_{M ≤ n < M + N} |a_n| ^ 2`, where `u / q` uses the natural value of `u` and the modulus
`q + 1` is indexed by `q ∈ range Q`. The fraction `u / q` lies at distance at least `1 / (q Q)`
from every other reduced fraction with denominator at most `Q`, which gives the weight
`(N + (3 / 2) q Q)⁻¹` of the modulus `q`. -/
theorem sum_range_inv_mul_sum_units_norm_sum_Ico_fourierChar_sq_le (Q : ℕ) (M : ℤ) (N : ℕ)
    (a : ℤ → ℂ) :
    ∑ q ∈ range Q, ((N : ℝ) + 3 / 2 * (q + 1 : ℕ) * Q)⁻¹ *
        ∑ u : (ZMod (q + 1))ˣ, ‖∑ n ∈ Ico M (M + N), a n *
          (Real.fourierChar ((n : ℝ) * (((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ))) : ℂ)‖ ^ 2 ≤
      ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  set x : (Σ q : ℕ, (ZMod (q + 1))ˣ) → ℝ :=
    fun i ↦ ((i.2 : ZMod (i.1 + 1)).val : ℝ) / (i.1 + 1 : ℕ)
  set δ : (Σ q : ℕ, (ZMod (q + 1))ˣ) → ℝ := fun i ↦ 1 / (((i.1 + 1 : ℕ) : ℝ) * Q)
  calc _ = ∑ i ∈ (range Q).sigma fun q ↦ (univ : Finset (ZMod (q + 1))ˣ),
        ((N : ℝ) + 3 / 2 * (δ i)⁻¹)⁻¹ *
          ‖∑ n ∈ Ico M (M + N), a n * (Real.fourierChar ((n : ℝ) * x i) : ℂ)‖ ^ 2 := by
        rw [sum_sigma]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [mul_sum, mul_assoc (3 / 2 : ℝ)]
        simp only [δ, x, one_div, inv_inv]
    _ ≤ _ := sum_inv_mul_norm_sum_Ico_fourierChar_sq_le _ M N a (fun i hi ↦ ?_) ?_
  · simp only [mem_sigma, mem_range] at hi
    have : 0 < Q := by omega
    positivity
  -- Distinct labels `(q, u)` give distinct reduced fractions, whose denominators are at most `Q`.
  rintro ⟨q, u⟩ hi ⟨q', u'⟩ hj hne
  simp only [mem_sigma, mem_range, mem_univ, and_true] at hi hj
  have hle : ((q + 1 : ℕ) : ℝ) * (q' + 1 : ℕ) ≤ (q + 1 : ℕ) * Q := by
    gcongr
    exact_mod_cast (by omega : q' + 1 ≤ Q)
  exact (one_div_le_one_div_of_le (by positivity) hle).trans
    (one_div_mul_le_norm_val_div_sub_val_div hne)

end TauCeti
