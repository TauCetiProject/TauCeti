/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Enumerative.StarsAndBars
import TauCeti.Data.Fin.PartialProd

/-!
# Bridges with steps at least `-1`

A tuple `(x₁, …, xₖ)` of integers is a *bridge tuple* (`TauCeti.IsBridgeTuple`) if, with `x₀ = 0`,
every step `xⱼ - xⱼ₋₁` is at least `-1` and `xₖ = 0`: the path `x₀, x₁, …, xₖ` starts and ends at
`0` and goes down by at most `1` at each step. The empty tuple is a bridge tuple.

Adding `1` to every step identifies the bridge tuples of length `k` with the `k`-tuples of natural
numbers of sum `k` (`TauCeti.bridgeTupleEquiv`). Hence there are `(2 * k - 1).choose (k - 1)` of
them, which is `1` for `k = 0` (`TauCeti.natCard_bridgeTuple`). They describe the labels around
one vertex in the labelled trees that encode bipartite planar maps.

## References

* C. Marzouk, *On scaling limits of planar maps with stable face-degrees*, ALEA Lat. Am. J.
  Probab. Math. Stat. 15 (2018), 1089–1122, https://arxiv.org/abs/1803.07899v1, §2.2, (1), p. 6,
  where the set of bridge tuples of length `k` is denoted `Bₖ⁺`, and §2.4, p. 9.
* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree sequence*,
  Random Structures Algorithms 53 (2018), 448–503, https://arxiv.org/abs/1612.08618v2, Remark 2,
  p. 13, for the number of bridge tuples.
-/

public section

namespace TauCeti

variable {k : ℕ}

/-- A tuple `x = (x₁, …, xₖ)` of integers is a bridge tuple if, with `x₀ = 0`, one has
`xⱼ₋₁ - 1 ≤ xⱼ` for `1 ≤ j ≤ k`, and `xₖ = 0`. The entry `xⱼ` is `x (j - 1)`, and the tuple
`(x₀, …, xₖ)` is `Fin.cons 0 x`. -/
def IsBridgeTuple (x : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, (Fin.cons 0 x : Fin (k + 1) → ℤ) i.castSucc - 1 ≤ x i) ∧
    (Fin.cons 0 x : Fin (k + 1) → ℤ) (Fin.last k) = 0

theorem isBridgeTuple_def (x : Fin k → ℤ) :
    IsBridgeTuple x ↔ (∀ i : Fin k, (Fin.cons 0 x : Fin (k + 1) → ℤ) i.castSucc - 1 ≤ x i) ∧
      (Fin.cons 0 x : Fin (k + 1) → ℤ) (Fin.last k) = 0 :=
  Iff.rfl

/-- The empty tuple is a bridge tuple. -/
@[simp] theorem isBridgeTuple_fin_zero (x : Fin 0 → ℤ) : IsBridgeTuple x :=
  ⟨fun i ↦ i.elim0, by simp⟩

/-- A nonempty tuple is a bridge tuple iff its first entry is at least `-1`, it goes down by at
most `1` from each entry to the next, and its last entry is `0`. -/
theorem isBridgeTuple_succ_iff {x : Fin (k + 1) → ℤ} :
    IsBridgeTuple x ↔
      -1 ≤ x 0 ∧ (∀ i : Fin k, x i.castSucc - 1 ≤ x i.succ) ∧ x (Fin.last k) = 0 := by
  simp [isBridgeTuple_def, Fin.forall_fin_succ, ← Fin.succ_last, and_assoc, neg_le_iff_add_nonneg]

/-- A tuple of length `1` is a bridge tuple iff its entry is `0`. -/
@[simp] theorem isBridgeTuple_fin_one {x : Fin 1 → ℤ} : IsBridgeTuple x ↔ x 0 = 0 := by
  rw [isBridgeTuple_succ_iff]
  simp +contextual

/-- The differences `y 1 - a, …, y k - a`, for `k ≥ 1`, form a bridge tuple iff the numbers
`a, y 1, …, y k` go down by at most `1` at each step and the last one is `a`. -/
theorem isBridgeTuple_sub_iff (hk : 1 ≤ k) (a : ℤ) (y : ℕ → ℤ) :
    (IsBridgeTuple fun j : Fin k ↦ y (j.val + 1) - a) ↔
      a - 1 ≤ y 1 ∧ (∀ j, 1 ≤ j → j < k → y j - 1 ≤ y (j + 1)) ∧ y k = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [isBridgeTuple_succ_iff]
  refine and_congr (by simp) (and_congr ⟨fun h j hj hjk ↦ ?_, fun h i ↦ ?_⟩ ?_)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have := h ⟨j, by omega⟩
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  · have := h (i + 1) (by omega) (by omega)
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · simp [sub_eq_zero]

/-- The zero tuple is a bridge tuple. -/
@[simp] theorem isBridgeTuple_zero : IsBridgeTuple (0 : Fin k → ℤ) := by
  cases k <;> simp [isBridgeTuple_succ_iff]

/-- The steps `xⱼ - xⱼ₋₁` of a bridge tuple, plus `1`, are nonnegative. -/
private theorem IsBridgeTuple.sub_cons_add_one_nonneg {x : Fin k → ℤ} (h : IsBridgeTuple x)
    (i : Fin k) : 0 ≤ x i - (Fin.cons 0 x : Fin (k + 1) → ℤ) i.castSucc + 1 := by
  linarith [h.1 i]

/-- Bridge tuples of length `k` correspond to `k`-tuples of natural numbers of sum `k`: the `i`-th
number is the `i`-th step of the bridge tuple plus `1`. -/
def bridgeTupleEquiv (k : ℕ) :
    {x : Fin k → ℤ // IsBridgeTuple x} ≃ {a : Fin k → ℕ // ∑ i, a i = k} where
  toFun x := ⟨fun i ↦ (x.val i - (Fin.cons 0 x.val : Fin (k + 1) → ℤ) i.castSucc + 1).toNat, by
    zify
    simp_rw [Int.toNat_of_nonneg (x.property.sub_cons_add_one_nonneg _), Finset.sum_add_distrib,
      ← neg_add_eq_sub]
    rw [← Fin.partialSum_last, Fin.partialSum_neg_cons_zero_add, x.property.2]
    simp⟩
  invFun a := ⟨fun i ↦ Fin.partialSum (fun j ↦ (a.val j : ℤ) - 1) i.succ, by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp_rw [Fin.cons_zero_partialSum_succ, Fin.partialSum_succ]
      linarith [(a.val i).cast_nonneg (α := ℤ)]
    · rw [Fin.cons_zero_partialSum_succ, Fin.partialSum_last, Finset.sum_sub_distrib,
        ← Nat.cast_sum, a.property]
      simp⟩
  left_inv x := by
    ext i
    simp_rw [Int.toNat_of_nonneg (x.property.sub_cons_add_one_nonneg _), add_sub_cancel_right,
      ← neg_add_eq_sub, Fin.partialSum_neg_cons_zero_add, Fin.cons_succ]
  right_inv a := by
    ext i
    simp_rw [Fin.cons_zero_partialSum_succ, Fin.partialSum_succ]
    simp

/-- The `i`-th number attached to a bridge tuple is its `i`-th step plus `1`. -/
@[simp] theorem bridgeTupleEquiv_apply_coe (x : {x : Fin k → ℤ // IsBridgeTuple x}) (i : Fin k) :
    ((bridgeTupleEquiv k x).val i : ℤ) =
      x.val i - (Fin.cons 0 x.val : Fin (k + 1) → ℤ) i.castSucc + 1 :=
  Int.toNat_of_nonneg (x.property.sub_cons_add_one_nonneg i)

/-- The bridge tuple attached to natural numbers `a` has the steps `a j - 1`. -/
@[simp] theorem bridgeTupleEquiv_symm_apply_coe (a : {a : Fin k → ℕ // ∑ i, a i = k})
    (i : Fin k) :
    ((bridgeTupleEquiv k).symm a).val i =
      Fin.partialSum (fun j ↦ (a.val j : ℤ) - 1) i.succ :=
  (rfl)

/-- There are `(2 * k - 1).choose (k - 1)` bridge tuples of length `k`. For `k = 0` this is `1`,
with the truncated subtraction of natural numbers. -/
theorem natCard_bridgeTuple :
    Nat.card {x : Fin k → ℤ // IsBridgeTuple x} = (2 * k - 1).choose (k - 1) := by
  rw [Nat.card_congr ((bridgeTupleEquiv k).trans (List.lengthSumEquivFinSum k k).symm),
    List.card_length_sum_eq_choose, ← two_mul]
  cases k with
  | zero => rfl
  | succ k => simpa [Nat.mul_succ] using Nat.choose_symm_half k

/-- There are finitely many bridge tuples of each length. -/
instance finite_bridgeTuple : Finite {x : Fin k → ℤ // IsBridgeTuple x} :=
  Nat.finite_of_card_ne_zero <| natCard_bridgeTuple (k := k) ▸ (Nat.choose_pos (by omega)).ne'

end TauCeti
