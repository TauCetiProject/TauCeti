/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Order.SuccPred.Int

/-!
# Discrete intermediate values

A sequence in a linearly ordered successor order that increases by at most one successor at
each step attains every value between its initial and final values. Downward jumps and repeated
values are allowed (`Nat.exists_mem_Icc_eq_of_le_succ`). For integer-valued functions on
integer intervals, `Set.Icc.exists_eq_of_step` gives the corresponding result for downward steps.

This separates finite level crossing from the limit argument in
`TauCeti.map_atTop_eq_of_le_add_one`: a sequence tending to infinity with eventually bounded
upward steps takes every sufficiently large natural value.
-/

public section

namespace Nat

/-- **Discrete intermediate value theorem.** If a sequence increases by at most one successor
at each step between `a` and `b`, then it attains every value between `f a` and `f b` at an index
in `[a, b]`. No restriction is imposed on downward jumps. -/
theorem exists_mem_Icc_eq_of_le_succ {α : Type*} [LinearOrder α] [SuccOrder α]
    {f : ℕ → α} {a b : ℕ} {y : α} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → f (i + 1) ≤ Order.succ (f i))
    (ha : f a ≤ y) (hb : y ≤ f b) : ∃ i ∈ Set.Icc a b, f i = y := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, ⟨le_rfl, le_rfl⟩, le_antisymm ha hb⟩
  | succ b hab ih =>
    by_cases hy : y ≤ f b
    · obtain ⟨i, hi, hfi⟩ :=
        ih (fun i hai hib ↦ hstep i hai (hib.trans (Nat.lt_succ_self b))) hy
      exact ⟨i, ⟨hi.1, hi.2.trans (Nat.le_succ b)⟩, hfi⟩
    · exact ⟨b + 1, ⟨hab.trans (Nat.le_succ b), le_rfl⟩,
        le_antisymm ((hstep b hab (Nat.lt_succ_self b)).trans
          (Order.succ_le_of_lt (lt_of_not_ge hy))) hb⟩

end Nat

namespace Set.Icc

/-- An integer-valued function on a nonempty integer interval takes the value `k` if it
starts at or above `k`, ends at or below `k`, and drops by at most one per step. -/
theorem exists_eq_of_step {l u k : ℤ} (f : Set.Icc l u → ℤ) (hlu : l ≤ u)
    (hl : k ≤ f ⟨l, le_rfl, hlu⟩) (hu : f ⟨u, hlu, le_rfl⟩ ≤ k)
    (hstep : ∀ i j : Set.Icc l u, (j : ℤ) = i + 1 → f i ≤ f j + 1) :
    ∃ i, f i = k := by
  let n := (u - l).toNat
  have hn : l + (n : ℤ) = u := by omega
  let v (i : ℕ) := Set.projIcc l u hlu (l + (i : ℤ))
  let g (i : ℕ) := -f (v i)
  have hfirst : g 0 ≤ -k := by
    simpa only [g, v, Int.natCast_zero, add_zero, Set.projIcc_left, neg_le_neg_iff] using hl
  have hlast : -k ≤ g n := by
    simpa only [g, v, hn, Set.projIcc_right, neg_le_neg_iff] using hu
  have hv (i : ℕ) (hi : i ≤ n) : (v i : ℤ) = l + (i : ℤ) := by
    have hmem : l + (i : ℤ) ∈ Set.Icc l u := ⟨by omega, by omega⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem hlu hmem)
  have hsucc (i : ℕ) (_ : 0 ≤ i) (hi : i < n) : g (i + 1) ≤ Order.succ (g i) := by
    have hnext : (v (i + 1) : ℤ) = (v i : ℤ) + 1 := by
      rw [hv i (by omega), hv (i + 1) (by omega)]
      omega
    have h := hstep (v i) (v (i + 1)) hnext
    rw [Order.succ_eq_add_one]
    dsimp only [g]
    omega
  obtain ⟨i, _, hi⟩ := Nat.exists_mem_Icc_eq_of_le_succ (Nat.zero_le n) hsucc hfirst hlast
  exact ⟨v i, neg_injective hi⟩

end Set.Icc
