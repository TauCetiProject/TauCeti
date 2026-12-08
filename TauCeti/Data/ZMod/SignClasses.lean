/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.IntervalCases

/-!
# Block counting in the two sign classes

Index the natural numbers `p` by the block `(p + 1) / q` of length `q`. A block contains at most
two integers in the residue classes `±1` modulo `q`, namely those with `(p + 1) % q` equal to `0`
or `2`. So a sum over such integers, with each weight majorized by a nonnegative weight of its
block, is at most twice the sum of the block weights. Harmonic and power sums over the sign
classes follow by choosing the block weights.
-/

public section

open Finset

namespace TauCeti

/-- Each block indexed by `(p + 1) / q` contains at most two integers in the sign classes
modulo `q`. For `p ≥ 2` the block index is positive, so a nonnegative block weight `g`
majorizing the individual weights `f` bounds their sum by twice the sum of the block weights. -/
theorem sum_le_two_nsmul_sum_Ioc_of_natCast_eq_one_or_neg_one
    {α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α]
    {s : Finset ℕ} {q X : ℕ} {f g : ℕ → α}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ (p + 1) / q ≤ X ∧ ((p : ZMod q) = 1 ∨ (p : ZMod q) = -1))
    (hg : ∀ j ∈ Ioc 0 X, 0 ≤ g j)
    (hfg : ∀ p ∈ s, 0 < (p + 1) / q → f p ≤ g ((p + 1) / q)) :
    ∑ p ∈ s, f p ≤ 2 • ∑ j ∈ Ioc 0 X, g j := by
  let e (p : ℕ) := ((p + 1) / q, (p + 1) % q)
  have he (p : ℕ) : q * (e p).1 + (e p).2 = p + 1 := Nat.div_add_mod _ _
  have hmem (p : ℕ) (hp : p ∈ s) : e p ∈ Ioc 0 X ×ˢ ({0, 2} : Finset ℕ) := by
    obtain ⟨hp₂, hpX, hpq⟩ := hs p hp
    have hr : (e p).2 = 0 ∨ (e p).2 = 2 := by
      rcases hpq with h | h
      · have hcast : ((p + 1 : ℕ) : ZMod q) = (2 : ℕ) := by
          simp [Nat.cast_succ, h, one_add_one_eq_two]
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        suffices 2 % q = 0 ∨ 2 % q = 2 by simpa only [e, hmod]
        by_cases hq : 2 < q
        · exact Or.inr (Nat.mod_eq_of_lt hq)
        · interval_cases q <;> decide
      · have hcast : ((p + 1 : ℕ) : ZMod q) = 0 := by simp [Nat.cast_succ, h]
        exact Or.inl (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast))
    have hj : 0 < (e p).1 := Nat.pos_of_ne_zero fun hz ↦ by
      have heq := he p
      rw [hz, mul_zero, zero_add] at heq
      omega
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hj, hpX⟩, by simpa only [mem_insert, mem_singleton]⟩
  calc
    _ ≤ ∑ i ∈ Ioc 0 X ×ˢ ({0, 2} : Finset ℕ), g i.1 := by
      refine sum_le_sum_of_injOn e ?_ ?_ (fun p hp ↦ hfg p hp (mem_Ioc.mp (mem_product.mp
        (hmem p hp)).1).1) (fun i hi _ ↦ hg i.1 (mem_product.mp hi).1)
      · intro a _ b _ hab
        have := congrArg (fun i : ℕ × ℕ ↦ q * i.1 + i.2) hab
        simpa only [he, Nat.add_right_cancel_iff] using this
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        exact hmem p hp
    _ = _ := by
      simp only [sum_product, sum_const, card_insert_of_notMem (by decide : 0 ∉ {2}),
        card_singleton, Nat.reduceAdd, ← smul_sum]

end TauCeti
