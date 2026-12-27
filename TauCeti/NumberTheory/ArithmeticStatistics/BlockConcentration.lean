/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Concentration of block decompositions

A *block decomposition* of a natural number `g` is a finite family of pairs `(k j, n j)` of
natural numbers with `∑ j, k j * n j = g`. In the count of principally polarized abelian
varieties over a prime field by Lipnowski and Tsimerman, an abelian variety isogenous to
`A₁ ^ n₁ × ⋯ × A_r ^ n_r`, with the `A j` simple, pairwise non-isogenous and with `End⁰(A j)` a
CM field `L j`, gives the blocks `(k j, n j) = ([K j : ℚ], n j)`, where `K j` is the totally real
subfield of `L j`. This excludes the simple surface with Frobenius polynomial `(x ^ 2 - p) ^ 2`,
whose `End⁰` is a quaternion algebra. The logarithm of the number of orbits of the model ring
`∏ j, M_{n j}(O_{L j})` on its positive symmetric units is at most
`(1 / 2) * ∑ j, k j * n j ^ 2 * log (n j) + O(g ^ 2)`: this is their bound (55) of §5.4.5,
corrected by the factor `1 / 2`. Their Conjecture 5.2 compares it with the logarithm of the
number of principal polarizations up to `O(g ^ 2)`.

This file shows that this quantity is small unless a single block with `k j = 1`, a power of one
elliptic curve, carries almost all of `g`. The input is the convex concentration inequality
`Finset.sum_sq_le_of_le_mul_sum`: a block with `k j ≥ 2` behaves like two coordinates of
size `k j * n j / 2`, so only the blocks with `k j = 1` can concentrate.

## Main results

* `TauCeti.sum_mul_sq_le_of_le_mul_sum`: if every block with `k j = 1` has `n j ≤ ε * g`, then
  `∑ j, k j * n j ^ 2 ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2`.
* `TauCeti.sum_mul_sq_mul_log_le`: under the same hypothesis,
  `∑ j, k j * n j ^ 2 * log (n j) ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 * log g`.
* `TauCeti.half_sum_mul_sq_mul_log_add_mul_sq_lt`: the weighted square concentration, after
  Lipnowski–Tsimerman: if `0 < g`, no block has `k j = 1` and `n j ≥ 0.99 * g`, and
  `C < 0.0049 * log g`, then `(1 / 2) * ∑ j, k j * n j ^ 2 * log (n j) + C * g ^ 2` is less than
  `0.495 * g ^ 2 * log g`. The threshold `0.495` replaces the printed threshold `0.99` of their
  Proposition 5.10, which is never reached once the factor `1 / 2` is restored.
* `TauCeti.eventually_half_sum_mul_sq_mul_log_add_mul_sq_lt`: for every `C`, this holds for all
  large enough `g`.

## References

* M. Lipnowski and J. Tsimerman, *How large is A_g(𝔽_q)?*, Duke Math. J. 167 (2018),
  3403–3453, arXiv:1511.02212, proof of Proposition 5.10.
-/

public section

open Finset Filter Real

namespace TauCeti

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A block with `k ≠ 1` satisfies `k * x ^ 2 ≤ (k * x) ^ 2 / 2`, since `k = 0` or `k ≥ 2`. -/
private lemma natCast_mul_sq_le_sq_div_two {k : ℕ} (hk : k ≠ 1) (x : R) :
    k * x ^ 2 ≤ (k * x) ^ 2 / 2 := by
  rcases Nat.eq_zero_or_pos k with h₀ | h₀
  · simp [h₀]
  · have : (2 : R) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : R) ≤ k) (sub_nonneg.2 this))
      (sq_nonneg x)]

/-- The constant `ε ^ 2 + (1 - ε) ^ 2` does not increase when `ε < 1 / 2` is replaced by `1 / 2`,
where it attains its minimum `1 / 2`. -/
private lemma max_sq_add_one_sub_max_sq_le (ε : R) :
    max ε (1 / 2) ^ 2 + (1 - max ε (1 / 2)) ^ 2 ≤ ε ^ 2 + (1 - ε) ^ 2 := by
  rcases le_total ε (1 / 2) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (2 * ε - 1)]
  · rw [max_eq_left h]

/-- **Concentration of a block decomposition.** Let `n j ≥ 0` and natural numbers `k j` have
`∑ j, k j * n j = g`, and let every block with `k j = 1` have `n j ≤ ε * g`. Then
`∑ j, k j * n j ^ 2 ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2`. Blocks with `k j ≠ 1` are unconstrained:
for them `k j * n j ^ 2` is at most `(k j * n j) ^ 2 / 2`. -/
theorem sum_mul_sq_le_of_le_mul_sum {ι : Type*} {s : Finset ι} {k : ι → ℕ} {n : ι → R} {ε : R}
    (hn : ∀ j ∈ s, 0 ≤ n j) (hε : ∀ j ∈ s, k j = 1 → n j ≤ ε * ∑ i ∈ s, k i * n i) :
    ∑ j ∈ s, k j * n j ^ 2 ≤ (ε ^ 2 + (1 - ε) ^ 2) * (∑ j ∈ s, k j * n j) ^ 2 := by
  set g := ∑ j ∈ s, (k j : R) * n j
  have hkn : ∀ j ∈ s, 0 ≤ (k j : R) * n j := fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (hn j hj)
  have hg : 0 ≤ g := sum_nonneg hkn
  -- Split each block with `k j ≠ 1` into two coordinates of size `k j * n j / 2`, and keep a
  -- block with `k j = 1` as the single coordinate `n j`.
  let y : ι × Bool → R := fun p ↦
    if k p.1 = 1 then (if p.2 then n p.1 else 0) else k p.1 * n p.1 / 2
  have hy : ∀ j, y (j, true) + y (j, false) = k j * n j := fun j ↦ by
    by_cases h : k j = 1 <;> simp [y, h]
  have hysum : ∑ p ∈ s ×ˢ univ, y p = g := by
    simp only [sum_product, Fintype.sum_bool, hy, g]
  have hy₀ : ∀ p ∈ s ×ˢ univ, 0 ≤ y p := fun p hp ↦ by
    have := hkn p.1 (mem_product.1 hp).1
    have := hn p.1 (mem_product.1 hp).1
    simp only [y]
    split_ifs <;> positivity
  -- Every coordinate is at most `max ε (1 / 2) * g`.
  have hy₁ : ∀ p ∈ s ×ˢ univ, y p ≤ max ε (1 / 2) * ∑ q ∈ s ×ˢ univ, y q := fun p hp ↦ by
    have hp₁ := (mem_product.1 hp).1
    have hle : (k p.1 : R) * n p.1 ≤ g := single_le_sum hkn hp₁
    rw [hysum]
    simp only [y]
    split_ifs with h₁ h₂
    · exact (hε p.1 hp₁ h₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
    · exact mul_nonneg (le_max_of_le_right (by norm_num)) hg
    · calc (k p.1 : R) * n p.1 / 2 ≤ 1 / 2 * g := by linarith
        _ ≤ max ε (1 / 2) * g := mul_le_mul_of_nonneg_right (le_max_right _ _) hg
  have hsq : ∑ j ∈ s, (k j : R) * n j ^ 2 ≤ ∑ p ∈ s ×ˢ univ, y p ^ 2 := by
    rw [sum_product]
    refine sum_le_sum fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    by_cases h : k j = 1
    · simp [y, h]
    · simp only [y, h, ↓reduceIte]
      linarith [natCast_mul_sq_le_sq_div_two h (n j)]
  calc ∑ j ∈ s, (k j : R) * n j ^ 2 ≤ ∑ p ∈ s ×ˢ univ, y p ^ 2 := hsq
    _ ≤ (max ε (1 / 2) ^ 2 + (1 - max ε (1 / 2)) ^ 2) * (∑ p ∈ s ×ˢ univ, y p) ^ 2 :=
      sum_sq_le_of_le_mul_sum hy₀ hy₁
    _ ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 := by
      rw [hysum]
      exact mul_le_mul_of_nonneg_right (max_sq_add_one_sub_max_sq_le ε) (sq_nonneg g)

/-- **Concentration of a block decomposition, with logarithmic weights.** Let natural numbers
`k j`, `n j` have `∑ j, k j * n j = g`, and let every block with `k j = 1` have `n j ≤ ε * g`.
Then `∑ j, k j * n j ^ 2 * log (n j) ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 * log g`. -/
theorem sum_mul_sq_mul_log_le {ι : Type*} {s : Finset ι} {k n : ι → ℕ} {g : ℕ} {ε : ℝ}
    (hg : ∑ j ∈ s, k j * n j = g) (hε : ∀ j ∈ s, k j = 1 → (n j : ℝ) ≤ ε * g) :
    ∑ j ∈ s, (k j : ℝ) * n j ^ 2 * log (n j) ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 * log g := by
  have hgR : ∑ j ∈ s, (k j : ℝ) * n j = g := by exact_mod_cast hg
  -- Each `log (n j)` with `k j * n j ≠ 0` is at most `log g`, as `n j ≤ k j * n j ≤ g`.
  have hlog : ∀ j ∈ s, (k j : ℝ) * n j ^ 2 * log (n j) ≤ (k j : ℝ) * n j ^ 2 * log g := by
    intro j hj
    rcases Nat.eq_zero_or_pos (k j * n j) with h | h
    · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
    · have hle : n j ≤ g := hg ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h)).trans
        (single_le_sum (fun i _ ↦ Nat.zero_le (k i * n i)) hj)
      gcongr
      exact Nat.cast_pos.2 (Nat.pos_of_mul_pos_left h)
  calc ∑ j ∈ s, (k j : ℝ) * n j ^ 2 * log (n j) ≤ ∑ j ∈ s, (k j : ℝ) * n j ^ 2 * log g :=
        sum_le_sum hlog
    _ = (∑ j ∈ s, (k j : ℝ) * n j ^ 2) * log g := by rw [sum_mul]
    _ ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 * log g := by
      gcongr
      rw [← hgR]
      exact sum_mul_sq_le_of_le_mul_sum (fun j _ ↦ Nat.cast_nonneg _)
        fun j hj hk ↦ hgR ▸ hε j hj hk

/-- **Weighted square concentration**, after Lipnowski–Tsimerman. Let natural numbers `k j`,
`n j` have `∑ j, k j * n j = g > 0`, and let no block have both `k j = 1` and `n j ≥ 0.99 * g`. If
`C < 0.0049 * log g`, then `(1 / 2) * ∑ j, k j * n j ^ 2 * log (n j) + C * g ^ 2` is less than
`0.495 * g ^ 2 * log g`. -/
theorem half_sum_mul_sq_mul_log_add_mul_sq_lt {ι : Type*} {s : Finset ι} {k n : ι → ℕ} {g : ℕ}
    {C : ℝ} (hg₀ : 0 < g) (hg : ∑ j ∈ s, k j * n j = g)
    (hk : ∀ j ∈ s, k j = 1 → (n j : ℝ) < 0.99 * g) (hC : C < 0.0049 * log g) :
    1 / 2 * ∑ j ∈ s, (k j : ℝ) * n j ^ 2 * log (n j) + C * g ^ 2 < 0.495 * g ^ 2 * log g := by
  have h := sum_mul_sq_mul_log_le hg fun j hj h ↦ (hk j hj h).le
  have hg₂ : (0 : ℝ) < (g : ℝ) ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hC hg₂]

/-- **Weighted square concentration**, eventual form, after Lipnowski–Tsimerman. For every
`C`, all large enough `g` have the following property. If natural numbers `k j`, `n j` have
`∑ j, k j * n j = g`, and no block has both `k j = 1` and `n j ≥ 0.99 * g`, then
`(1 / 2) * ∑ j, k j * n j ^ 2 * log (n j) + C * g ^ 2 < 0.495 * g ^ 2 * log g`. -/
theorem eventually_half_sum_mul_sq_mul_log_add_mul_sq_lt (C : ℝ) :
    ∀ᶠ g : ℕ in atTop, ∀ {ι : Type*} {s : Finset ι} {k n : ι → ℕ},
      ∑ j ∈ s, k j * n j = g → (∀ j ∈ s, k j = 1 → (n j : ℝ) < 0.99 * g) →
        1 / 2 * ∑ j ∈ s, (k j : ℝ) * n j ^ 2 * log (n j) + C * g ^ 2 <
          0.495 * g ^ 2 * log g := by
  have hlog : Tendsto (fun g : ℕ ↦ 0.0049 * log g) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  filter_upwards [hlog.eventually_gt_atTop C, eventually_gt_atTop 0] with g hC hg₀
  exact fun hg hk ↦ half_sum_mul_sq_mul_log_add_mul_sq_lt hg₀ hg hk hC

end TauCeti
