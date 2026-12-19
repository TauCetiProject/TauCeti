/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Monotone.Defs
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Order.Fin.Basic

/-!
# Sums of strictly increasing tuples

The sums of `s` distinct elements of `{0, …, s + k - 1}` fill the interval from
`s.choose 2` to `s.choose 2 + s * k`. This lets one choose distinct exponents
with a prescribed total degree when applying the Combinatorial Nullstellensatz.

A superincreasing tuple, each entry larger than the sum of all later ones, is strictly decreasing
(`Fin.strictAnti_of_sum_Ioi_lt`).
-/

public section

namespace Fin

/-- Every increment up to `s * k` above the sum of `0, …, s - 1` is attained by
a strictly increasing tuple of `s` natural numbers below `s + k`. -/
theorem exists_strictMono_sum_eq_add_choose_two {s k m : ℕ} (hm : m ≤ s * k) :
    ∃ f : Fin s → ℕ, StrictMono f ∧ (∀ i, f i < s + k) ∧ ∑ i, f i = m + s.choose 2 := by
  induction s generalizing k m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hm0]⟩
  | succ s ih =>
    -- Give the last entry as much of the increment as possible. The remaining
    -- entries must stay strictly below it.
    have hrem : m - min k m ≤ s * min k m := by
      rw [Nat.succ_mul] at hm
      rcases le_total k m with h | h
      · rw [min_eq_left h]
        omega
      · simp [min_eq_right h]
    obtain ⟨f, hf, hlt, hsum⟩ := ih hrem
    refine ⟨Fin.snoc f (s + min k m), Fin.strictMono_snoc hf hlt, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact (hlt j).trans_le (by omega)
      · rw [Fin.snoc_last]
        omega
    · rw [Fin.sum_snoc, hsum, Nat.succ_choose_two]
      omega

/-- A superincreasing tuple, each entry larger than the sum of all later ones, is strictly
decreasing. -/
theorem strictAnti_of_sum_Ioi_lt {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] [CanonicallyOrderedAdd M] {m : ℕ} {x : Fin m → M}
    (hx : ∀ i, ∑ j ∈ Finset.Ioi i, x j < x i) : StrictAnti x := fun i _ hij ↦
  (Finset.single_le_sum (fun _ _ ↦ _root_.zero_le) (Finset.mem_Ioi.2 hij)).trans_lt (hx i)

end Fin
