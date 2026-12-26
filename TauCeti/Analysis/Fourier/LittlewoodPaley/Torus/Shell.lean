/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.WLOG

/-!
# Symmetric dyadic shells of the integer lattice

The zero frequency forms block zero. Each positive block is the difference of two symmetric
integer cubes. These blocks are pairwise disjoint and cover every finite-dimensional integer
lattice, giving the frequency partition used by periodic dyadic projections.
-/

public section

namespace TauCeti

variable {d : Type*}

/-- The symmetric dyadic shells of the integer lattice, with the constant mode as block zero.
For a positive block index `k`, all coordinates have absolute value below `2^k`, and at least
one has absolute value at least `2^(k-1)`. -/
def dyadicTorusShell (k : ℕ) : Set (d → ℤ) :=
  if k = 0 then {0} else
    {n | (∀ i, |n i| < (2 : ℤ) ^ k) ∧ ∃ i, (2 : ℤ) ^ (k - 1) ≤ |n i|}

/-- Block zero consists precisely of the constant frequency. -/
@[simp]
theorem dyadicTorusShell_zero : dyadicTorusShell (d := d) 0 = {0} := by
  simp [dyadicTorusShell]

/-- Membership in a positive block is bounded above in every coordinate and below in at
least one coordinate. -/
@[simp]
theorem mem_dyadicTorusShell_succ {j : ℕ} {n : d → ℤ} :
    n ∈ dyadicTorusShell (j + 1) ↔
      (∀ i, |n i| < (2 : ℤ) ^ (j + 1)) ∧ ∃ i, (2 : ℤ) ^ j ≤ |n i| := by
  simp [dyadicTorusShell]

/-- Each positive block is the difference of two symmetric integer cubes. -/
theorem dyadicTorusShell_succ_eq_sdiff (j : ℕ) :
    dyadicTorusShell (d := d) (j + 1) =
      {n | ∀ i, |n i| < (2 : ℤ) ^ (j + 1)} \ {n | ∀ i, |n i| < (2 : ℤ) ^ j} := by
  ext n
  simp [dyadicTorusShell]

/-- The symmetric integer shells, including the zero block, are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicTorusShell :
    Pairwise (fun j k : ℕ ↦ Disjoint
      (dyadicTorusShell (d := d) j) (dyadicTorusShell k)) := by
  intro j k hjk
  wlog h : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (le_of_not_gt h) hjk.symm)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  apply Set.disjoint_left.mpr
  intro n hj hk
  obtain ⟨-, i, hi⟩ := mem_dyadicTorusShell_succ.mp hk
  cases j with
  | zero =>
    have hn : n = 0 := by simpa using hj
    subst n
    simpa using (pow_pos (by norm_num : (0 : ℤ) < 2) k).not_ge hi
  | succ j =>
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : j + 1 ≤ k)
    exact (not_lt_of_ge (hpow.trans hi)) ((mem_dyadicTorusShell_succ.mp hj).1 i)

/-- Every integer frequency lies in exactly one symmetric shell, including the zero block. -/
theorem existsUnique_mem_dyadicTorusShell [Finite d] (n : d → ℤ) :
    ∃! k, n ∈ dyadicTorusShell k := by
  classical
  have hex : ∃ k : ℕ, ∀ i, |n i| < (2 : ℤ) ^ k := by
    obtain ⟨b, hb⟩ := Finite.exists_le (fun i ↦ |n i|)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt b (by norm_num : (1 : ℤ) < 2)
    exact ⟨k, fun i ↦ (hb i).trans_lt hk⟩
  have hk : n ∈ dyadicTorusShell (Nat.find hex) := by
    cases heq : Nat.find hex with
    | zero =>
      have hn := Nat.find_spec hex
      rw [heq] at hn
      simpa [Int.abs_lt_one_iff, funext_iff] using hn
    | succ j =>
      apply mem_dyadicTorusShell_succ.mpr
      refine ⟨by simpa [heq] using Nat.find_spec hex, ?_⟩
      have hmin := Nat.find_min hex (by omega : j < Nat.find hex)
      simpa only [not_forall, not_lt] using hmin
  refine ⟨Nat.find hex, hk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicTorusShell hne) hj hk

end TauCeti
