/-
Copyright (c) 2026 Axiom Math, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import TauCeti.Data.Nat.Interval
import TauCeti.Order.Filter.AtTopBot

/-!
# Counting and gaps for `Nat.nth`

`Nat.nth p k` is the `k`-th natural number satisfying `p`, and `0` when `p` holds at most `k`
times. Mathlib's `Nat.nth_count` identifies it whenever a witness is available: if `p n` holds and
`p` has exactly `k` predecessors below `n`, then `nth p k = n`. What is missing is the converse
bookkeeping — the *only if* half, including the degenerate branch — which is what a case analysis
on the value of `nth p k` needs.

`Nat.nth_eq_iff` supplies it: `nth p k = m` exactly when `m` is a counting witness, or else
`m = 0` and no counting witness exists at all. The two branches are mutually exclusive, and a
counting witness is unique when it exists, because `Nat.count p` strictly increases across a point
where `p` holds.

The degenerate branch is not a technicality that can be assumed away: `nth p k = 0` really does
happen when `p` has at most `k` witnesses, and a description of the fibres of `nth` has to name
that case. This makes the statement a usable membership criterion — for instance, it exhibits each
fibre of `x ↦ Nat.nth (fun i => x i = a) k` as a countable Boolean combination of conditions on
finitely many of the values of `x`.

## Main results

* `Nat.nth_eq_zero_of_forall_count_ne`: with no counting witness, `Nat.nth` takes its junk
  value.
* `Nat.nth_eq_iff`: the fibres of `Nat.nth p`.
* `Nat.frequently_nth_add_sub_le_of_frequently_card_filter`: recurring clusters of elements
  satisfying a predicate give recurring bounded gaps in its enumeration.
-/

public section

open Filter

namespace Nat

/-- **Without a counting witness `Nat.nth` is junk.** If no `n` satisfying `p` has exactly `k`
predecessors satisfying `p`, then `p` holds at most `k` times, so `Nat.nth p k` is `0`. -/
theorem nth_eq_zero_of_forall_count_ne {p : ℕ → Prop} [DecidablePred p] {k : ℕ}
    (h : ∀ n, p n → count p n ≠ k) : nth p k = 0 := by
  by_contra h'
  exact h _ (nth_mem_of_ne_zero h') (count_nth fun hf => lt_card_toFinset_of_nth_ne_zero h' hf)

/-- **The fibres of `Nat.nth p`.** The value `Nat.nth p k` is `m` exactly when either `m` is the
counting witness for `k` — it satisfies `p` and has exactly `k` predecessors satisfying `p` — or
there is no counting witness at all and `m` is the junk value `0`. -/
theorem nth_eq_iff {p : ℕ → Prop} [DecidablePred p] {k m : ℕ} :
    nth p k = m ↔ (p m ∧ count p m = k) ∨ (m = 0 ∧ ∀ n, ¬(p n ∧ count p n = k)) := by
  grind [nth_count, nth_eq_zero_of_forall_count_ne]

/-- If arbitrarily large translates of `H` contain at least `m + 1` elements satisfying `p`,
then the gap from the `j`-th to the `(j + m)`-th element satisfying `p` is at most the diameter
of `H` for arbitrarily large `j`. The counting argument is adapted from Axiom Math's
[bounded-gaps endgame](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Endgame/ManyPrimes.lean)
and [translation step](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Endgame/Main.lean). -/
theorem frequently_nth_add_sub_le_of_frequently_card_filter {p : ℕ → Prop} [DecidablePred p]
    {H : Finset ℕ} (hH : H.Nonempty) {m : ℕ}
    (h : ∃ᶠ n in atTop, m + 1 ≤ (H.filter fun t ↦ p (n + t)).card) :
    ∃ᶠ j in atTop, nth p (j + m) - nth p j ≤ H.max' hH - H.min' hH := by
  have hp : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    obtain ⟨n, hn, hcount⟩ := frequently_atTop.mp h (N + 1)
    obtain ⟨t, ht⟩ := Finset.card_pos.mp ((Nat.zero_lt_succ m).trans_le hcount)
    exact ⟨n + t, (Finset.mem_filter.mp ht).2, hn.trans (Nat.le_add_right _ _)⟩
  refine frequently_atTop.mpr fun J ↦ ?_
  obtain ⟨n, hn, hcount⟩ := frequently_atTop.mp h (nth p J)
  let a := n + H.min' hH
  let b := n + H.max' hH
  have hcard : m + 1 ≤ ((Finset.Icc a b).filter p).card := by
    refine hcount.trans (Finset.card_le_card_of_injOn (n + ·) ?_ ?_)
    · intro t ht
      obtain ⟨htH, hpt⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.add_le_add_left (H.min'_le t htH) n, Nat.add_le_add_left (H.le_max' t htH) n⟩,
        hpt⟩
    · intro t _ u _ htu
      exact Nat.add_left_cancel htu
  let j := count p a
  have hJ : J ≤ j := by
    rw [← count_nth_of_infinite hp J]
    exact count_monotone p (hn.trans (Nat.le_add_right _ _))
  have hfirst : a ≤ nth p j := le_nth_count hp a
  have hindex : j + m < count p (b + 1) := by
    rw [card_filter_Icc_eq_count_sub] at hcard
    dsimp only [j]
    omega
  have hlast : nth p (j + m) ≤ b := Nat.le_of_lt_succ (nth_lt_of_lt_count hindex)
  refine ⟨j, hJ, ?_⟩
  dsimp only [a, b] at hfirst hlast
  omega

/-- A uniform bound on consecutive gaps of an infinite subset of the natural
numbers gives a point in each of `(x-M,x]` and `(x,x+M]`. Only gaps starting in
`[b,x]` are needed, provided that this interval contains a point of the set. -/
theorem _root_.Set.Infinite.exists_mem_Ioc_of_nth_gap_le {P : ℕ → Prop}
    (hP : (Set.ofPred P).Infinite)
    {b x M : ℝ} (hstart : ∃ r : ℕ, P r ∧ b ≤ r ∧ (r : ℝ) ≤ x)
    (hgap : ∀ n : ℕ, b ≤ (nth P n : ℝ) → (nth P n : ℝ) ≤ x →
      (nth P (n + 1) : ℝ) - nth P n ≤ M) :
    (∃ p : ℕ, P p ∧ x - M < p ∧ (p : ℝ) ≤ x) ∧
    (∃ q : ℕ, P q ∧ x < q ∧ (q : ℝ) ≤ x + M) := by
  classical
  obtain ⟨r, hr, hbr, hrx⟩ := hstart
  obtain ⟨n, hn, hp', hq'⟩ := (nth_strictMono hP).tendsto_atTop.exists_le_lt_succ
    (a := count P r) (x := ⌊x⌋₊) (by rw [nth_count hr]; exact le_floor hrx)
  have hpx := (le_floor_iff ((cast_nonneg r).trans hrx)).mp hp'
  have hxq : x < (nth P (n + 1) : ℝ) := Nat.lt_of_floor_lt hq'
  have hp : b ≤ (nth P n : ℝ) :=
    hbr.trans (cast_le.mpr ((nth_count hr).ge.trans (nth_monotone hP hn)))
  have h := hgap n hp hpx
  exact ⟨⟨_, nth_mem_of_infinite hP n, by linarith, hpx⟩,
    ⟨_, nth_mem_of_infinite hP (n + 1), hxq, by linarith⟩⟩

end Nat
