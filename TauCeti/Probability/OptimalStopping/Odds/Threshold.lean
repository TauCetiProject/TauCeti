/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Bernoulli.UniqueSuccess

/-!
# The odds threshold

For independent trials `0, …, n - 1` with success probabilities `p j`, write
`A k = ∏_{k ≤ j < n} (1 - p j)` for the probability of no success among trials `k, …, n - 1` and
`B k = TauCeti.oneSuccessProb p k n` for the probability of exactly one. The *odds threshold*
`TauCeti.oddsThreshold p n` is the largest `k < n` with `A k ≤ B k`, and `0` if there is none.
When every `p j < 1`, dividing by `A k > 0` shows that `A k ≤ B k` says that the odds
`p j / (1 - p j)`, `k ≤ j < n`, sum to at least `1`
(`TauCeti.prod_le_oneSuccessProb_iff_one_le_sum_div`), which is Bruss's formulation; a trial with
`p j = 1` makes `A k = 0` for every `k ≤ j`, so it counts as having infinite odds.

For success probabilities in `[0, 1]` the indices `k < n` with `A k ≤ B k` form an initial segment
(`TauCeti.prod_le_oneSuccessProb_of_le`), so the threshold separates them from the indices above it,
where `B k < A k`. This is what makes the value `oneSuccessProb p (max i (oddsThreshold p n)) n`
of the stopping problem started at trial `i` satisfy the backward-induction (Bellman) equation
`TauCeti.oneSuccessProb_max_oddsThreshold`: at trial `i` the gambler either stops on a success,
winning when no later trial succeeds, or goes on to trial `i + 1`.

## Main definitions

* `TauCeti.oddsThreshold p n`: the largest `k < n` at which no success among trials `k, …, n - 1`
  is at most as likely as exactly one, and `0` if there is none.

## Main results

* `TauCeti.prod_le_oneSuccessProb_iff_one_le_sum_div`: when every `p j < 1`, the defining
  condition says that the odds sum to at least `1`.
* `TauCeti.prod_le_oneSuccessProb_of_le`: the defining condition passes from `k` down to every
  `m ≤ k`.
* `TauCeti.lt_of_prod_le_oneSuccessProb`: the defining condition can only hold at an index
  `k < n`.
* `TauCeti.oddsThreshold_lt`, `TauCeti.le_oddsThreshold_iff`,
  `TauCeti.prod_le_oneSuccessProb_oddsThreshold`,
  `TauCeti.oneSuccessProb_lt_prod_of_oddsThreshold_lt`: the threshold is below `n`, it is the
  largest index satisfying the condition, and the condition fails above it.
* `TauCeti.le_oddsThreshold_iff_one_le_sum_div`: when every `p j < 1`, the threshold is the
  largest index from which the odds sum to at least `1`.
* `TauCeti.oneSuccessProb_max_oddsThreshold`: the backward-induction equation for the value of
  the stopping problem started at trial `i`.
* `TauCeti.oneSuccessProb_le_oneSuccessProb_oddsThreshold`: among the rules that stop on the first
  success from a fixed trial `k` on, the one from the odds threshold wins most often.

## References

* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391, Theorem 1, for
  the threshold.
* R. Dendievel, *New developments of the odds theorem*, arXiv:1212.1391 (2012), Theorem 1, for the
  threshold when some `p j = 1`.
-/

public section

open Finset

namespace TauCeti

variable {p : ℕ → ℝ} {n k m : ℕ}

/-- The odds threshold of trials `0, …, n - 1` with success probabilities `p`: the largest `k < n`
such that the probability `∏ (1 - p j)` of no success among trials `k, …, n - 1` is at most the
probability `oneSuccessProb p k n` of exactly one, and `0` if there is none. When every `p j < 1`
the condition at `k` says that the odds `p j / (1 - p j)`, `k ≤ j < n`, sum to at least `1`. -/
noncomputable def oddsThreshold (p : ℕ → ℝ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | k < n ∧ ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n}

/-- The odds threshold as a supremum. -/
theorem oddsThreshold_def (p : ℕ → ℝ) (n : ℕ) :
    oddsThreshold p n =
      sSup {k : ℕ | k < n ∧ ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n} :=
  (rfl)

/-- The set defining the odds threshold is bounded by `n`. -/
private theorem bddAbove_setOf_prod_le_oneSuccessProb (p : ℕ → ℝ) (n : ℕ) :
    BddAbove {k : ℕ | k < n ∧ ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n} :=
  ⟨n, fun _ hk ↦ hk.1.le⟩

/-- **The condition in terms of the odds.** If `p j < 1` for `k ≤ j < n`, then no success among
trials `k, …, n - 1` is at most as likely as exactly one exactly when the odds `p j / (1 - p j)`
sum to at least `1`. -/
theorem prod_le_oneSuccessProb_iff_one_le_sum_div (hp : ∀ j ∈ Ico k n, p j < 1) :
    ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n ↔ 1 ≤ ∑ j ∈ Ico k n, p j / (1 - p j) := by
  rw [oneSuccessProb_eq_prod_mul_sum_div fun j hj ↦ (hp j hj).ne,
    le_mul_iff_one_le_right (prod_pos fun j hj ↦ sub_pos.2 (hp j hj))]

/-- The condition at `k + 1` gives the condition at `k`: trial `k` multiplies the probability of
no success by `1 - p k`, and the probability of exactly one success becomes at least `1 - p k`
times what it was. -/
private theorem prod_le_oneSuccessProb_of_add_one (hk : k < n) (hp₀ : 0 ≤ p k) (hp₁ : p k ≤ 1)
    (hA : 0 ≤ ∏ j ∈ Ico (k + 1) n, (1 - p j))
    (h : ∏ j ∈ Ico (k + 1) n, (1 - p j) ≤ oneSuccessProb p (k + 1) n) :
    ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n := by
  rw [prod_eq_prod_Ico_succ_bot hk, oneSuccessProb_of_lt hk]
  nlinarith

/-- **The condition is inherited downwards.** For success probabilities in `[0, 1]`, if no success
among trials `k, …, n - 1` is at most as likely as exactly one, the same holds from every `m ≤ k`
on. -/
theorem prod_le_oneSuccessProb_of_le (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1) (hmk : m ≤ k)
    (h : ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n) :
    ∏ j ∈ Ico m n, (1 - p j) ≤ oneSuccessProb p m n := by
  induction k, hmk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rcases lt_or_ge k n with hk | hk
    · exact ih (prod_le_oneSuccessProb_of_add_one hk (hp k hk).1 (hp k hk).2
        (prod_nonneg fun j hj ↦ sub_nonneg.2 (hp j (mem_Ico.1 hj).2).2) h)
    · -- There are no trials from `k + 1` on, so the condition fails there.
      rw [Ico_eq_empty_of_le (by omega), prod_empty, oneSuccessProb_of_le (by omega)] at h
      norm_num at h

/-- The defining condition can only hold at a trial: from `n` on there is no success, which is
more likely than exactly one. -/
theorem lt_of_prod_le_oneSuccessProb
    (h : ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n) : k < n := by
  by_contra hk
  rw [Ico_eq_empty_of_le (not_lt.1 hk), prod_empty, oneSuccessProb_of_le (not_lt.1 hk)] at h
  norm_num at h

/-- Every index satisfying the defining condition is at most the odds threshold. -/
theorem le_oddsThreshold (h : ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n) :
    k ≤ oddsThreshold p n :=
  le_csSup (bddAbove_setOf_prod_le_oneSuccessProb p n) ⟨lt_of_prod_le_oneSuccessProb h, h⟩

/-- If some index satisfies the defining condition, the odds threshold is below `n` and satisfies
it. -/
private theorem oddsThreshold_mem
    (h : ∃ k, ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n) :
    oddsThreshold p n < n ∧
      ∏ j ∈ Ico (oddsThreshold p n) n, (1 - p j) ≤ oneSuccessProb p (oddsThreshold p n) n := by
  obtain ⟨k, hkp⟩ := h
  have hk := lt_of_prod_le_oneSuccessProb hkp
  exact Nat.sSup_mem (s := {k : ℕ | k < n ∧ ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n})
    ⟨k, hk, hkp⟩ (bddAbove_setOf_prod_le_oneSuccessProb p n)

/-- If some index satisfies the defining condition, the odds threshold satisfies it. -/
theorem prod_le_oneSuccessProb_oddsThreshold
    (h : ∃ k, ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n) :
    ∏ j ∈ Ico (oddsThreshold p n) n, (1 - p j) ≤ oneSuccessProb p (oddsThreshold p n) n :=
  (oddsThreshold_mem h).2

/-- If no `k < n` satisfies the defining condition, the odds threshold is `0`. -/
theorem oddsThreshold_eq_zero
    (h : ∀ k < n, oneSuccessProb p k n < ∏ j ∈ Ico k n, (1 - p j)) : oddsThreshold p n = 0 := by
  have hempty : {k : ℕ | k < n ∧ ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk ↦ (h k hk.1).not_ge hk.2
  rw [oddsThreshold_def, hempty, sSup_empty, Nat.bot_eq_zero]

/-- A positive odds threshold satisfies the defining condition. -/
theorem prod_le_oneSuccessProb_oddsThreshold_of_pos (h : 0 < oddsThreshold p n) :
    ∏ j ∈ Ico (oddsThreshold p n) n, (1 - p j) ≤ oneSuccessProb p (oddsThreshold p n) n := by
  refine prod_le_oneSuccessProb_oddsThreshold (not_forall_not.1 fun hne ↦ h.ne' ?_)
  exact oddsThreshold_eq_zero fun k _ ↦ lt_of_not_ge (hne k)

/-- With at least one trial, the odds threshold is a trial. -/
theorem oddsThreshold_lt (hn : n ≠ 0) : oddsThreshold p n < n := by
  by_cases h : ∃ k, ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n
  · exact (oddsThreshold_mem h).1
  · rw [oddsThreshold_eq_zero fun k _ ↦ lt_of_not_ge fun hle ↦ h ⟨k, hle⟩]
    omega

/-- **The condition fails above the threshold.** For every `m` beyond the odds threshold, exactly
one success among trials `m, …, n - 1` is less likely than none. -/
theorem oneSuccessProb_lt_prod_of_oddsThreshold_lt (h : oddsThreshold p n < m) :
    oneSuccessProb p m n < ∏ j ∈ Ico m n, (1 - p j) :=
  lt_of_not_ge fun hle ↦ h.not_ge (le_oddsThreshold hle)

/-- **The threshold is the largest index satisfying the condition.** For success probabilities in
`[0, 1]` and `k ≠ 0`, the odds threshold is at least `k` exactly when no success among trials
`k, …, n - 1` is at most as likely as exactly one. -/
theorem le_oddsThreshold_iff (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1) (hk : k ≠ 0) :
    k ≤ oddsThreshold p n ↔ ∏ j ∈ Ico k n, (1 - p j) ≤ oneSuccessProb p k n :=
  ⟨fun h ↦ prod_le_oneSuccessProb_of_le hp h
    (prod_le_oneSuccessProb_oddsThreshold_of_pos (by omega)), le_oddsThreshold⟩

/-- **The threshold by the sum of the odds.** For success probabilities in `[0, 1]` that are below
`1` on trials `k, …, n - 1`, and `k ≠ 0`, the odds threshold is at least `k` exactly when the odds
`p j / (1 - p j)` of trials `k, …, n - 1` sum to at least `1`. -/
theorem le_oddsThreshold_iff_one_le_sum_div (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1)
    (hp' : ∀ j ∈ Ico k n, p j < 1) (hk : k ≠ 0) :
    k ≤ oddsThreshold p n ↔ 1 ≤ ∑ j ∈ Ico k n, p j / (1 - p j) := by
  rw [le_oddsThreshold_iff hp hk, prod_le_oneSuccessProb_iff_one_le_sum_div hp']

/-- **The backward-induction equation of the odds problem.** For success probabilities in
`[0, 1]` and `i < n`, write `V i = oneSuccessProb p (max i (oddsThreshold p n)) n`. Then `V i` is
`p i` times the larger of `∏ (1 - p j)` over `i < j < n` (the probability that no later trial
succeeds, the reward for stopping on a success at trial `i`) and `V (i + 1)`, plus `1 - p i` times
`V (i + 1)`. -/
theorem oneSuccessProb_max_oddsThreshold (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1) {i : ℕ} (hi : i < n) :
    oneSuccessProb p (max i (oddsThreshold p n)) n =
      p i * max (∏ j ∈ Ico (i + 1) n, (1 - p j))
          (oneSuccessProb p (max (i + 1) (oddsThreshold p n)) n) +
        (1 - p i) * oneSuccessProb p (max (i + 1) (oddsThreshold p n)) n := by
  rcases lt_or_ge i (oddsThreshold p n) with hs | hs
  · -- Before the threshold the value is constant: stopping at `i` is never better.
    rw [max_eq_right hs.le, max_eq_right (by omega : i + 1 ≤ oddsThreshold p n)]
    have hle : ∏ j ∈ Ico (i + 1) n, (1 - p j) ≤ oneSuccessProb p (oddsThreshold p n) n := by
      refine le_trans ?_ (prod_le_oneSuccessProb_oddsThreshold_of_pos (by omega))
      refine prod_le_prod_of_subset_of_le_one₀ (Ico_subset_Ico_left (by omega))
        (fun j hj ↦ sub_nonneg.2 (hp j (mem_Ico.1 hj).2).2) fun j hj _ ↦ ?_
      linarith [(hp j (mem_Ico.1 hj).2).1]
    rw [max_eq_right hle]
    ring
  · -- From the threshold on, stopping on a success is better than going on.
    rw [max_eq_left hs, max_eq_left (by omega : oddsThreshold p n ≤ i + 1),
      max_eq_left (oneSuccessProb_lt_prod_of_oddsThreshold_lt (by omega)).le,
      oneSuccessProb_of_lt hi]
    ring

/-- **The odds threshold is the best starting trial.** For success probabilities in `[0, 1]`, the
probability `oneSuccessProb p k n` of exactly one success among trials `k, …, n - 1`, which is the
winning probability of the rule that stops on the first success from trial `k` on, is largest at
`k = oddsThreshold p n`. -/
theorem oneSuccessProb_le_oneSuccessProb_oddsThreshold (hp : ∀ j < n, 0 ≤ p j ∧ p j ≤ 1) (k : ℕ) :
    oneSuccessProb p k n ≤ oneSuccessProb p (oddsThreshold p n) n := by
  -- `V i` is the value of the stopping problem started at trial `i`.
  set V : ℕ → ℝ := fun i ↦ oneSuccessProb p (max i (oddsThreshold p n)) n with hV
  have hbellman {i : ℕ} (hi : i < n) := oneSuccessProb_max_oddsThreshold hp hi
  -- The value can only decrease as trials pass.
  have hanti {i : ℕ} (hi : i ≤ n) : V i ≤ V 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine le_trans ?_ (ih (by omega))
      have h := hbellman (i := i) (by omega)
      simp only [hV]
      nlinarith [le_max_right (∏ j ∈ Ico (i + 1) n, (1 - p j))
        (oneSuccessProb p (max (i + 1) (oddsThreshold p n)) n), (hp i (by omega)).1]
  -- Starting at trial `i` does at most as well as the value, by backward induction.
  have hle (d : ℕ) (hd : d ≤ n) : oneSuccessProb p (n - d) n ≤ V (n - d) := by
    induction d with
    | zero => simp [hV]
    | succ d ih =>
      have hi : n - (d + 1) < n := by omega
      have h := hbellman hi
      rw [show n - (d + 1) + 1 = n - d by omega] at h
      simp only [hV] at ih ⊢
      rw [h, oneSuccessProb_of_lt hi, show n - (d + 1) + 1 = n - d by omega]
      have := ih (by omega)
      nlinarith [le_max_left (∏ j ∈ Ico (n - d) n, (1 - p j))
        (oneSuccessProb p (max (n - d) (oddsThreshold p n)) n),
        le_max_right (∏ j ∈ Ico (n - d) n, (1 - p j))
        (oneSuccessProb p (max (n - d) (oddsThreshold p n)) n), (hp _ hi).1, (hp _ hi).2]
  rcases lt_or_ge k n with hk | hk
  · have h := (hle (n - k) (by omega)).trans (hanti (by omega))
    rw [Nat.sub_sub_self hk.le] at h
    simpa only [hV, Nat.zero_max] using h
  · rw [oneSuccessProb_of_le hk]
    exact oneSuccessProb_nonneg (fun j hj ↦ (hp j (mem_Ico.1 hj).2).1)
      fun j hj ↦ (hp j (mem_Ico.1 hj).2).2

end TauCeti
