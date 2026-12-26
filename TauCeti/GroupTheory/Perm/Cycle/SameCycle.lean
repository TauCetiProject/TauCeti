/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Iterates of a permutation

A permutation `f` has two points in the same cycle exactly when one is a natural iterate of the
other or vice versa (`Equiv.Perm.sameCycle_iff_exists_iterate_or_exists_iterate`). The entries of a
list that lie in pairwise different cycles of `f` are distinct
(`Equiv.Perm.nodup_of_pairwise_not_sameCycle`).
-/

public section

namespace Equiv.Perm

variable {α : Type*}

/-- Two points lie in the same cycle of a permutation iff one is a natural iterate of the other
or vice versa. -/
theorem sameCycle_iff_exists_iterate_or_exists_iterate (f : Perm α) {a b : α} :
    f.SameCycle a b ↔ (∃ n : ℕ, f^[n] a = b) ∨ ∃ n : ℕ, f^[n] b = a := by
  constructor
  · rintro ⟨i, hi⟩
    rcases le_or_gt (0 : ℤ) i with hnonneg | hneg
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
      left
      rw [zpow_natCast] at hi
      exact ⟨n, by rw [Equiv.Perm.iterate_eq_pow]; exact hi⟩
    · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hneg
      right
      rw [zpow_negSucc, Equiv.Perm.inv_def] at hi
      have h := congrArg (fun z ↦ (f ^ (n + 1)) z) hi
      have hleft : (f ^ (n + 1)) ((f ^ (n + 1)).symm a) = a :=
        Equiv.apply_symm_apply _ _
      rw [hleft] at h
      exact ⟨n + 1, by rw [Equiv.Perm.iterate_eq_pow]; exact h.symm⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
      exact hn
    · have hb : f.SameCycle b a := by
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
        exact hn
      exact hb.symm

/-- A list whose entries lie in pairwise different cycles of a permutation has no repeated
entries. -/
theorem nodup_of_pairwise_not_sameCycle {f : Perm α} {l : List α}
    (hl : l.Pairwise fun a b ↦ ¬ f.SameCycle a b) : l.Nodup :=
  hl.imp fun h heq ↦ h (by rw [heq])

end Equiv.Perm
