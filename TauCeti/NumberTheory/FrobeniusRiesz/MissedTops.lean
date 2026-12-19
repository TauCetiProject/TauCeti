/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.NumberTheory.PrimeCounting.PowerBand

/-!
# The weighted count of missed tops in a Frobenius Riesz sum

At a dropped prime the entire Riesz contribution is charged; elsewhere only the unserved tops
are charged. The logarithmically weighted count of these tops is an input to
`TauCeti.eventually_sum_frobeniusRieszSum_sub_netGain_le`. The three reasons for dropping a
prime (a large bad share, a short signed Frobenius orbit, or a prime power in the exclusion
band) may overlap. The bound counts a dropped prime just once.

The division into these losses follows Levent Alpöge's
`Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Finset Filter Real
open scoped NNReal

namespace TauCeti

private theorem sum_log_div_large_bad_share_le (candidates : Finset ℕ) (share : ℕ → ℝ≥0)
    (cutoff : ℝ) {B : ℝ}
    (hcost : ∑ p ∈ candidates, log p / p *
      ((if cutoff < (share p : ℝ) then 2 else 0) + 4 * (share p : ℝ)) ≤ B) :
    ∑ p ∈ candidates.filter (fun p ↦ cutoff < (share p : ℝ)), log p / p ≤ B / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [sum_mul, sum_filter]
  refine le_trans (sum_le_sum fun p _ ↦ ?_) hcost
  by_cases hp : cutoff < (share p : ℝ)
  · simp only [hp, ite_true]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · simp only [hp, ite_false, zero_add]
    positivity

private theorem sum_log_div_mul_card_missed_tops_le {τ : Type*} [DecidableEq τ]
    (P d₁ d₂ d₃ : Finset ℕ) (T : Finset τ) (served : ℕ → Finset τ) {A B C E : ℝ}
    (h₁ : ∑ p ∈ d₁, log p / p ≤ A) (h₂ : ∑ p ∈ d₂, log p / p ≤ B)
    (h₃ : ∑ p ∈ d₃, log p / p ≤ C)
    (hserved : ∑ p ∈ P.filter (· ∉ d₁ ∪ d₂ ∪ d₃), log p / p * (T \ served p).card ≤ E) :
    ∑ p ∈ P, log p / p * (if p ∈ d₁ ∪ d₂ ∪ d₃ then T else T \ served p).card ≤
      (A + B + C) * T.card + E := by
  let D := d₁ ∪ d₂ ∪ d₃
  let f (p : ℕ) : ℝ := log p / p
  have hnonneg (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hsum : (∑ p ∈ D, f p) ≤ A + B + C := by
    have hunion (s t : Finset ℕ) : (∑ p ∈ s ∪ t, f p) ≤ (∑ p ∈ s, f p) + ∑ p ∈ t, f p := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ hnonneg p)
    exact (hunion (d₁ ∪ d₂) d₃).trans
      (add_le_add ((hunion d₁ d₂).trans (add_le_add h₁ h₂)) h₃)
  have hdrop : (∑ p ∈ P.filter (· ∈ D), f p) ≤ A + B + C :=
    (sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
      (fun p _ _ ↦ hnonneg p)).trans hsum
  rw [← sum_filter_add_sum_filter_not P (· ∈ D)]
  calc
    _ = (∑ p ∈ P.filter (· ∈ D), f p) * T.card +
        ∑ p ∈ P.filter (· ∉ D), f p * (T \ served p).card := by
      rw [sum_mul]
      congr 1 <;> refine sum_congr rfl fun p hp ↦ ?_
      · rw [ite_eq_left (mem_filter.mp hp).2]
      · rw [ite_eq_right (mem_filter.mp hp).2]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hdrop (Nat.cast_nonneg T.card)) hserved

/-- Given a short-orbit budget `∑_{p ∈ short} log p / p ≤ 1 / x`, a bad-share cost of at most
`1 / x` over the candidates, and an unserved-top budget of `2 * #T / x` at the undropped primes,
the weighted count of charged tops in `P` is at most `(9/2) * #T / x` for all sufficiently large
`x`. The constant is `1/2 + 1 + 1 + 2`: the bad-share cost bounds the large-share candidates by
`1 / (2x)`, the short-orbit and band primes cost `1 / x` each, and the unserved tops cost
`2 * #T / x`.

In the Frobenius Riesz estimate, `P` is the set of inert primes below the gain cutoff. Charge every
top at a prime in `short` (the short-orbit exceptions), at a prime in `band` (a prime `p ≥ x ^ 2`
with a power in the exclusion interval `[(1 - ρ) * X, (1 + ρ) * X]`, where `0 ≤ X` and
`ρ ≤ x⁻²`), or at a candidate with bad share greater than `x ^ (-ε)`. Charge `T \ served p` at
every other prime.

The cutoff depends only on `L` and `δ` in the growth bound `log (2 * X) ≤ L * x ^ δ` for the
centre of the exclusion band, not on the prime sets, the bad shares, or the served tops. -/
theorem eventually_sum_log_div_mul_card_missed_tops_le (L : ℝ) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {τ : Type*} [DecidableEq τ] (P candidates short band : Finset ℕ) (T : Finset τ)
        (served : ℕ → Finset τ) (share : ℕ → ℝ≥0) (ε X ρ : ℝ),
      0 ≤ X → ρ ≤ (x ^ 2)⁻¹ → log (2 * X) ≤ L * x ^ δ →
      (∀ p ∈ band, x ^ 2 ≤ (p : ℝ) ∧
        ∃ k : ℕ, 0 < k ∧ (p : ℝ) ^ k ∈ Set.Icc ((1 - ρ) * X) ((1 + ρ) * X)) →
      (∑ p ∈ short, log p / p ≤ 1 / x) →
      (∑ p ∈ candidates, log p / p *
        ((if x ^ (-ε) < (share p : ℝ) then 2 else 0) + 4 * (share p : ℝ)) ≤ 1 / x) →
      let drop := candidates.filter (fun p ↦ x ^ (-ε) < (share p : ℝ)) ∪ short ∪ band
      (∑ p ∈ P.filter (· ∉ drop), log p / p * (T \ served p).card ≤ 2 * T.card / x) →
      ∑ p ∈ P, log p / p * (if p ∈ drop then T else T \ served p).card ≤
        (9 / 2 : ℝ) * T.card / x := by
  filter_upwards [eventually_sum_log_div_le_of_exists_pow_mem_Icc L hδ zero_lt_one] with x hband
  intro τ _ P candidates short band T served share ε X ρ hX hρ hlog hpower hshort hshare drop
    hserved
  have hband' : ∑ p ∈ band, log p / p ≤ 1 / x :=
    hband X ρ ⌈x ^ 2⌉₊ band hX hρ (Nat.le_ceil _) hlog fun p hp ↦ by
      obtain ⟨hp', hpow⟩ := hpower p hp
      exact ⟨Nat.ceil_le.mpr hp', hpow⟩
  have h := sum_log_div_mul_card_missed_tops_le P _ short band T served
    (sum_log_div_large_bad_share_le candidates share _ hshare) hshort hband' hserved
  exact h.trans_eq (by ring)

end TauCeti
