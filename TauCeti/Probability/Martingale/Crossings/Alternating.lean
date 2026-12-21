/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Crossings.Pathwise

/-!
# Upcrossings, alternations and the gains of the upcrossing strategy

Two pathwise facts about the number `U` of upcrossings of `[a, b]` by a sequence before a time `N`
(Mathlib's `MeasureTheory.upcrossingsBefore`).

* The upcrossing strategy, which holds one unit from each time the sequence is at most `a` to the
  next time it is at least `b`, gains at least `(b - a) U`, up to the loss `(a - f N)⁺` on a last,
  incomplete crossing. Mathlib's `MeasureTheory.mul_upcrossingsBefore_le` is the case `a ≤ f N`,
  without loss. Without this restriction, the inequality can be integrated for a process which
  is not a submartingale, and which therefore cannot be replaced by its truncation `(f - a)⁺`.
* There are at least `m` upcrossings before `N` if and only if there are `2 m` increasing times
  before `N` at which the sequence is alternately at most `a` and at least `b`. This turns the
  upcrossing count of an enumeration of a finite set of times into a statement about the set.

## Main statements

* `MeasureTheory.mul_upcrossingsBefore_le_sum_add_posPart`
* `MeasureTheory.le_upcrossingsBefore_iff_exists_alternating`

## References

* J. L. Doob, *Stochastic processes*, Wiley, 1953, Chapter VII.
-/

public section

open Finset

namespace MeasureTheory

variable {Ω : Type*} {a b : ℝ} {f : ℕ → Ω → ℝ} {N m n : ℕ} {ω : Ω}

/-- At times in `ℕ`, the stopped value of a sequence is its value at this time. -/
private theorem stoppedValue_natCast (τ : Ω → ℕ) :
    stoppedValue f (fun ω ↦ (τ ω : WithTop ℕ)) ω = f (τ ω) ω := by
  rw [stoppedValue, ← Nat.cast_id (τ ω), ← WithTop.coe_natCast,
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, Nat.cast_id]

/-- The upcrossing strategy is either out of the market or holds one unit. -/
theorem upcrossingStrat_eq_zero_or_one :
    upcrossingStrat a b f N n ω = 0 ∨ upcrossingStrat a b f N n ω = 1 := by
  -- the strategy is a sum of zeros and ones which is at most one
  have hle : upcrossingStrat a b f N n ω ≤ 1 := upcrossingStrat_le_one
  classical
  simp only [upcrossingStrat, Set.indicator_apply, Pi.one_apply, sum_boole] at hle ⊢
  norm_cast at hle ⊢
  omega

/-- **The gains of the upcrossing strategy.** With no assumption on the last value `f N`, the
upcrossing strategy gains at least `b - a` on each upcrossing of `[a, b]` completed before `N`, and
loses at most `(a - f N)⁺` on the last incomplete one. -/
theorem mul_upcrossingsBefore_le_sum_add_posPart (hab : a < b) :
    (b - a) * upcrossingsBefore a b f N ω ≤
      ∑ k ∈ range N, upcrossingStrat a b f N k ω * (f (k + 1) ω - f k ω) + (a - f N ω)⁺ := by
  obtain _ | M := N
  · simp [posPart_nonneg]
  -- Raise the last value to at least `a`: the crossings before `M + 1` do not see it.
  let g : ℕ → Ω → ℝ := Function.update f (M + 1) (fun ω ↦ max a (f (M + 1) ω))
  have hg (n : ℕ) (hn : n ≤ M) : g n = f n := Function.update_of_ne (by omega) _ _
  have hgM : g (M + 1) ω = f (M + 1) ω + (a - f (M + 1) ω)⁺ := by
    simp only [g, Function.update_self]
    rcases le_total a (f (M + 1) ω) with h | h
    · simp [h]
    · simp [h]
  have hcongr (n : ℕ) (hn : n ≤ M) : f n ω = g n ω := by rw [hg n hn]
  have key := mul_upcrossingsBefore_le (f := g) (N := M + 1) (ω := ω) (a := a)
    (by simp [g]) hab
  rw [upcrossingsBefore_succ_congr hcongr]
  simp only [upcrossingStrat_succ_congr hcongr, Pi.sub_apply] at key ⊢
  have hsum : ∑ k ∈ range M, upcrossingStrat a b g (M + 1) k ω * (g (k + 1) ω - g k ω) =
      ∑ k ∈ range M, upcrossingStrat a b g (M + 1) k ω * (f (k + 1) ω - f k ω) :=
    sum_congr rfl fun k hk ↦ by
      have hk := mem_range.1 hk
      rw [hcongr k (by omega), hcongr (k + 1) (by omega)]
  rw [sum_range_succ, hsum, hgM, ← hcongr M le_rfl] at key
  rw [sum_range_succ]
  have h1 : upcrossingStrat a b g (M + 1) M ω ≤ 1 := upcrossingStrat_le_one
  linarith [mul_le_of_le_one_left (posPart_nonneg (a - f (M + 1) ω)) h1]

/-- If a sequence is alternately at most `a` and at least `b` at `2 m` increasing times before `N`,
then its `m`-th upcrossing is completed before `N`. -/
private theorem upperCrossingTime_le_of_alternating {c : ℕ → ℕ}
    (hc : StrictMonoOn c (Set.Iio (2 * m))) (hcN : ∀ i < 2 * m, c i < N)
    (ha : ∀ i < m, f (c (2 * i)) ω ≤ a) (hb : ∀ i < m, b ≤ f (c (2 * i + 1)) ω) :
    ∀ k < m, upperCrossingTime a b f N (k + 1) ω ≤ c (2 * k + 1) := by
  have hlower (k : ℕ) (hk : k < m) (hU : upperCrossingTime a b f N k ω ≤ c (2 * k)) :
      upperCrossingTime a b f N (k + 1) ω ≤ c (2 * k + 1) := by
    rw [upperCrossingTime_succ_eq]
    refine Function.hittingBtwn_le_of_mem' ?_ (hcN _ (by omega)).le (hb k hk)
    exact (Function.hittingBtwn_le_of_mem' hU (hcN _ (by omega)).le (ha k hk)).trans
      (hc (by simp; omega) (by simp; omega) (by omega)).le
  intro k
  induction k with
  | zero => exact fun hk ↦ hlower 0 hk (by simp)
  | succ k ih =>
    exact fun hk ↦ hlower (k + 1) hk ((ih (by omega)).trans
      (hc (by simp; omega) (by simp; omega) (by omega)).le)

/-- **Upcrossings are alternations.** A sequence has at least `m` upcrossings of `[a, b]` before
`N` if and only if there are `2 m` strictly increasing times before `N` at which it is alternately
at most `a` and at least `b`. -/
theorem le_upcrossingsBefore_iff_exists_alternating (hab : a < b) :
    m ≤ upcrossingsBefore a b f N ω ↔
      ∃ c : ℕ → ℕ, StrictMonoOn c (Set.Iio (2 * m)) ∧ (∀ i < 2 * m, c i < N) ∧
        (∀ i < m, f (c (2 * i)) ω ≤ a) ∧ ∀ i < m, b ≤ f (c (2 * i + 1)) ω := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simpa using ⟨id, fun i hi ↦ by simp at hi⟩
  constructor
  · intro h
    have hN : 0 < N := by
      by_contra! hN
      obtain rfl : N = 0 := by omega
      simp at h
      omega
    have hU (i : ℕ) (hi : i < m) : upperCrossingTime a b f N (i + 1) ω < N :=
      upperCrossingTime_lt_of_le_upcrossingsBefore hN hab (by omega)
    have hL (i : ℕ) (hi : i < m) : lowerCrossingTime a b f N i ω < N :=
      lowerCrossingTime_lt_of_lt_upcrossingsBefore hN hab (by omega)
    -- the times are the successive lower and upper crossing times
    let c : ℕ → ℕ := fun j ↦ if Even j then lowerCrossingTime a b f N (j / 2) ω
      else upperCrossingTime a b f N (j / 2 + 1) ω
    have hc0 (i : ℕ) : c (2 * i) = lowerCrossingTime a b f N i ω := by simp [c]
    have hc1 (i : ℕ) : c (2 * i + 1) = upperCrossingTime a b f N (i + 1) ω := by
      simp [c, show (2 * i + 1) / 2 = i by omega]
    refine ⟨c, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · refine strictMonoOn_of_lt_succ Set.ordConnected_Iio fun j _ _ hj ↦ ?_
      simp only [Nat.succ_eq_succ, Nat.succ_eq_add_one, Set.mem_Iio] at hj ⊢
      obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
      · rw [hc0, hc1]
        exact lowerCrossingTime_lt_upperCrossingTime hab (hU i (by omega)).ne
      · rw [hc1, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hc0]
        exact upperCrossingTime_lt_lowerCrossingTime hab (hL (i + 1) (by omega)).ne
    · obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
      · exact hc0 j ▸ hL j (by omega)
      · exact hc1 j ▸ hU j (by omega)
    · rw [hc0, ← stoppedValue_natCast (f := f) (ω := ω) fun ω ↦ lowerCrossingTime a b f N i ω]
      exact stoppedValue_lowerCrossingTime (hL i hi).ne
    · rw [hc1,
        ← stoppedValue_natCast (f := f) (ω := ω) fun ω ↦ upperCrossingTime a b f N (i + 1) ω]
      exact stoppedValue_upperCrossingTime (hU i hi).ne
  · rintro ⟨c, hc, hcN, ha, hb⟩
    refine le_csSup (upperCrossingTime_lt_bddAbove hab) ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (upperCrossingTime_le_of_alternating hc hcN ha hb k (by omega)).trans_lt
      (hcN _ (by omega))

end MeasureTheory
