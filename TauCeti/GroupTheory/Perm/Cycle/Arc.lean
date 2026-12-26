/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The arc of a cycle between two of its points

Two distinct points `b` and `a` on a cycle of a permutation `f` of a finite type cut the cycle into
two arcs. This file constructs the open arc from `b` to `a`, as a set entered by `f` only from `b`
and left only to `a`.

## Main statements

* `Equiv.Perm.SameCycle.exists_arc`: the open arc of a cycle from one of its points to another one.
-/

public section

namespace Equiv.Perm.SameCycle

/-- Two points `b ≠ a` on a cycle of a permutation `f` cut it into two arcs: the arc `C` from `b`
to `a`, without its ends, is entered only from `b` and left only to `a`. -/
theorem exists_arc {X : Type*} [Finite X] {f : Equiv.Perm X} {a b : X}
    (h : f.SameCycle b a) (hab : a ≠ b) :
    ∃ C : Set X, a ∉ C ∧ b ∉ C ∧ (∀ s, s ∈ C ∨ s = b ↔ f s ∈ C ∨ f s = a) ∧
      ∀ s ∈ C, f.SameCycle b s := by
  classical
  have hex : ∃ m : ℕ, (f ^ m) b = a := h.exists_nat_pow_eq
  set m := Nat.find hex
  have hm : (f ^ m) b = a := Nat.find_spec hex
  have hmin (k : ℕ) (hk : k < m) : (f ^ k) b ≠ a := Nat.find_min hex hk
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hab (by simpa [h0] using hm.symm)
  refine ⟨{s | ∃ k : ℕ, 0 < k ∧ k < m ∧ (f ^ k) b = s}, ?_, ?_, fun s => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨k, -, hk, hka⟩
    exact hmin k hk hka
  · rintro ⟨k, hk0, hk, hkb⟩
    refine hmin (m - k) (by omega) ?_
    rw [← hm, ← Nat.sub_add_cancel hk.le, pow_add, Equiv.Perm.mul_apply, hkb,
      Nat.sub_add_cancel hk.le]
  · intro hs
    obtain ⟨k, hk, rfl⟩ : ∃ k < m, (f ^ k) b = s := by
      rcases hs with ⟨k, -, hk, hs⟩ | rfl
      exacts [⟨k, hk, hs⟩, ⟨0, hm0, Eq.refl _⟩]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with hk | hk
    · exact Or.inl ⟨k + 1, k.succ_pos, hk, Eq.refl _⟩
    · exact Or.inr (by rw [← hm, ← hk])
  · intro hs
    obtain ⟨k, hk0, hk, hks⟩ : ∃ k, 0 < k ∧ k ≤ m ∧ (f ^ k) b = f s := by
      rcases hs with ⟨k, hk0, hk, hs⟩ | hs
      exacts [⟨k, hk0, hk.le, hs⟩, ⟨m, hm0, le_rfl, hm.trans hs.symm⟩]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    rw [Nat.succ_eq_add_one, pow_succ', Equiv.Perm.mul_apply, f.injective.eq_iff] at hks
    rcases j.eq_zero_or_pos with rfl | hj
    · exact Or.inr (by simpa using hks.symm)
    · exact Or.inl ⟨j, hj, by omega, hks⟩
  · rintro s ⟨k, -, -, rfl⟩
    exact ⟨k, by simp⟩

end Equiv.Perm.SameCycle
