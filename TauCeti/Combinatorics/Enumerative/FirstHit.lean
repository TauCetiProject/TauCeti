/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Cutting a first-hit path at an intermediate level

Let `x₀, x₁, …` be integers at least `-1` and consider the walk `j + k + x₀ + ⋯ + x_{s-1}`,
started at `j + k` with `j, k ∈ ℕ`. Since the walk goes down one unit at a time, it visits the
level `k` before it reaches `0`. Cutting a path that first hits `0` at time `t` at its first visit
to `k` splits it into a path from `j` first hitting `0` at some time `l` and a path from `k`,
driven by the remaining steps, first hitting `0` at time `t - l`. The converse also holds.

## Main results

* `TauCeti.firstHit_add_iff`: the decomposition at the first visit to the level `k`.
-/

public section

open Finset

namespace TauCeti

/-- **Decomposition of a first-hit path at an intermediate level.** If the steps `x₀, …, x_{t-1}`
are at least `-1`, then the walk started at `j + k` first hits `0` at time `t` if and only if
`t = l + r`, where the walk started at `j` first hits `0` at time `l` and the walk started at `k`
with the steps `x_l, x_{l+1}, …` first hits `0` at time `r`. -/
theorem firstHit_add_iff {x : ℕ → ℤ} {t : ℕ} (hx : ∀ i < t, -1 ≤ x i) (j k : ℕ) :
    ((∀ s < t, 0 < ((j + k : ℕ) : ℤ) + ∑ i ∈ range s, x i) ∧
        ((j + k : ℕ) : ℤ) + ∑ i ∈ range t, x i = 0) ↔
      ∃ p ∈ antidiagonal t,
        ((∀ s < p.1, 0 < (j : ℤ) + ∑ i ∈ range s, x i) ∧ (j : ℤ) + ∑ i ∈ range p.1, x i = 0) ∧
        (∀ s < p.2, 0 < (k : ℤ) + ∑ i ∈ range s, x (p.1 + i)) ∧
          (k : ℤ) + ∑ i ∈ range p.2, x (p.1 + i) = 0 := by
  constructor
  · rintro ⟨hpos, hzero⟩
    -- `l` is the first time at which the walk started at `j` is not positive.
    have hex : ∃ l, (j : ℤ) + ∑ i ∈ range l, x i ≤ 0 := ⟨t, by push_cast at hzero; omega⟩
    classical
    have hlt : Nat.find hex ≤ t := Nat.find_min' hex (by push_cast at hzero; omega)
    have hbefore : ∀ s < Nat.find hex, 0 < (j : ℤ) + ∑ i ∈ range s, x i :=
      fun s hs ↦ not_le.1 (Nat.find_min hex hs)
    have hhit := Nat.find_spec hex
    generalize Nat.find hex = l at hlt hbefore hhit
    -- The walk goes down one unit at a time, so it is at `0` at that time.
    have hl : (j : ℤ) + ∑ i ∈ range l, x i = 0 := by
      cases l with
      | zero => simp only [range_zero, sum_empty] at hhit ⊢; omega
      | succ l =>
        have h₁ := hbefore l l.lt_succ_self
        have h₂ := hx l hlt
        rw [sum_range_succ] at hhit ⊢
        omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlt
    refine ⟨(l, r), mem_antidiagonal.2 rfl, ⟨hbefore, hl⟩, fun s hs ↦ ?_, ?_⟩ <;> dsimp only at *
    · have := hpos (l + s) (by omega)
      rw [sum_range_add] at this
      push_cast at this
      omega
    · rw [sum_range_add] at hzero
      push_cast at hzero
      omega
  · rintro ⟨⟨l, r⟩, hlr, ⟨hbefore, hl⟩, hafter, hr⟩
    obtain rfl : l + r = t := mem_antidiagonal.1 hlr
    dsimp only at *
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rcases lt_or_ge s l with h | h
      · have := hbefore s h
        push_cast
        omega
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
        have := hafter u (by omega)
        rw [sum_range_add]
        push_cast
        omega
    · rw [sum_range_add]
      push_cast
      omega

end TauCeti
