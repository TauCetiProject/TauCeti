/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycles and two points

A permutation which is a single cycle on a set `{a, b}` of two distinct points exchanges them. If a
permutation fixes neither `a` nor `b` and does not exchange them, then `{a, b}` contains none of its
cycles.

## Main statements

* `Equiv.Perm.IsCycleOn.apply_eq_of_pair`: a permutation which is a single cycle on `{a, b}`, with
  `a ≠ b`, sends `a` to `b`.
* `Equiv.Perm.exists_mem_compl_pair_sameCycle`: if a permutation fixes neither `a` nor `b` and does
  not exchange them, then each of its cycles has another point.
-/

public section

namespace Equiv.Perm.IsCycleOn

variable {α : Type*} {f : Equiv.Perm α} {a b : α}

/-- A permutation which is a single cycle on a set `{a, b}` of two distinct points sends `a` to
`b`. Since `{a, b} = {b, a}`, it also sends `b` to `a`. -/
theorem apply_eq_of_pair (hf : f.IsCycleOn {a, b}) (hab : a ≠ b) : f a = b := by
  have hmem : a ∈ ({a, b} : Set α) := Set.mem_insert a {b}
  rcases hf.1.mapsTo hmem with h | h
  · exact absurd h (hf.apply_ne (Set.nontrivial_pair hab) hmem)
  · exact h

end Equiv.Perm.IsCycleOn

namespace Equiv.Perm

/-- If `σ` fixes neither `a` nor `b` and does not exchange them, then every cycle of `σ` has a point
other than `a` and `b`. -/
theorem exists_mem_compl_pair_sameCycle {α : Type*} {σ : Perm α} {a b : α} (ha : σ a ≠ a)
    (hb : σ b ≠ b) (hab : ¬ (σ a = b ∧ σ b = a)) (x : α) :
    ∃ z ∈ ({a, b} : Set α)ᶜ, σ.SameCycle z x := by
  have hstep (y : α) : σ.SameCycle (σ y) y := sameCycle_apply_left.2 (SameCycle.refl _ _)
  -- The point after `a`, or the one after that, is neither `a` nor `b`.
  have key {a b : α} (ha : σ a ≠ a) (hb : σ b ≠ b) (hab : ¬ (σ a = b ∧ σ b = a)) :
      ∃ z ∈ ({a, b} : Set α)ᶜ, σ.SameCycle z a := by
    by_cases h : σ a = b
    · exact ⟨σ b, by simpa [hb] using fun h' ↦ hab ⟨h, h'⟩, (hstep b).trans (h ▸ hstep a)⟩
    · exact ⟨σ a, by simp [ha, h], hstep a⟩
  by_cases hx : x ∈ ({a, b} : Set α)ᶜ
  · exact ⟨x, hx, SameCycle.refl _ _⟩
  obtain rfl | rfl := Set.notMem_compl_iff.1 hx
  · exact key ha hb hab
  · rw [Set.pair_comm]
    exact key hb ha fun h ↦ hab h.symm

end Equiv.Perm
