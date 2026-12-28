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

A sequence in a partially ordered successor order that increases by at most one successor at
each step attains every value between its initial and final values. Downward jumps and repeated
values are allowed (`Nat.exists_mem_Icc_eq_of_le_succ`). For integer-valued functions on
integer intervals, `TauCeti.exists_eq_of_le_add_one` gives the version for downward steps.

This separates finite level crossing from the limit argument in
`Filter.Tendsto.map_atTop_eq_of_le_succ`: a sequence tending to infinity with eventually bounded
upward steps takes every sufficiently large value.
-/

public section

namespace Nat

/-- **Discrete intermediate value theorem.** If a sequence increases by at most one successor
at each step between `a` and `b`, then it attains every value between `f a` and `f b` at an index
in `[a, b]`. No restriction is imposed on downward jumps. -/
theorem exists_mem_Icc_eq_of_le_succ {α : Type*} [PartialOrder α] [SuccOrder α]
    {f : ℕ → α} {a b : ℕ} {y : α} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → f (i + 1) ≤ Order.succ (f i))
    (ha : f a ≤ y) (hb : y ≤ f b) : ∃ i ∈ Set.Icc a b, f i = y := by
  by_contra! hne
  have hlt : ∀ i, a ≤ i → i ≤ b → f i < y := fun i hai ↦ by
    induction i, hai using Nat.le_induction with
    | base => exact fun _ ↦ ha.lt_of_ne (hne a ⟨le_rfl, hab⟩)
    | succ i hai ih =>
      intro hib
      have hle : f (i + 1) ≤ y :=
        (hstep i hai (Nat.lt_of_succ_le hib)).trans
          (Order.succ_le_of_lt (ih (Nat.le_of_succ_le hib)))
      exact hle.lt_of_ne (hne (i + 1) ⟨hai.trans (Nat.le_succ i), hib⟩)
  exact (hlt b hab le_rfl).not_ge hb

end Nat

namespace TauCeti

/-- An integer-valued function on a nonempty integer interval takes the value `k` if it
starts at or above `k`, ends at or below `k`, and drops by at most one per step. -/
theorem exists_eq_of_le_add_one {l u k : ℤ} (hlu : l ≤ u) (f : Set.Icc l u → ℤ)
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

end TauCeti
