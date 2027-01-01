/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.Extend

/-!
# Decreasing functions on `Fin (n + 1)`

For every set `S` of adjacent positions `i.castSucc, i.succ` in `Fin (n + 1)` there is a
decreasing integer function on `Fin (n + 1)` whose adjacent values agree exactly at the positions
in `S`: start at `0` and subtract one at each step not in `S`. Such functions label the standard
block-triangular subgroups of `GLₙ₊₁` by the adjacent coordinates lying in a common block.

If every adjacent drop `h i.castSucc - h i.succ` of a function `h` on `Fin (m + 1)` with values in
an ordered ring is at least `d`, then `h a - h b ≥ d (b - a)` for `a ≤ b`.
Conversely, if a decreasing function with values in a linearly ordered group drops by more than
`n • c` in total, then it drops by more than `c` between two adjacent positions. So the step
function with the value `c` before this drop and `0` after it can be subtracted, and the result is
still decreasing.

## Main results

* `Fin.exists_antitone_castSucc_eq_succ_iff_mem`: a decreasing `w : Fin (n + 1) → ℤ` with
  `w i.castSucc = w i.succ` exactly for `i ∈ S`.
* `Fin.mul_sub_le_sub_of_le_sub_succ`: adjacent drops of at least `d` add up to a drop of at least
  `d (b - a)` from `a` to `b`.
* `Fin.mul_add_le_of_forall_add_succ_le`: the form for a nonpositive bound `c`, with the constant
  `n * c` for all pairs of positions.
* `Fin.antitone_and_nonneg_of_antitone_extend_castLE`: if `(a₀, …, aₘ₋₁, 0, …, 0)` is weakly
  decreasing, with at least one zero added, then so is `a`, and its entries are nonnegative.
* `Antitone.exists_antitone_sub_indicator_Iio`: a step function can be split off a decreasing
  function with a large total drop.
-/

public section

namespace Fin

/-- For every set `S` of adjacent positions there is a decreasing integer weight on
`Fin (n + 1)` whose adjacent values are equal exactly at `S`: subtract one at each step not in
`S`. -/
theorem exists_antitone_castSucc_eq_succ_iff_mem {n : ℕ} (S : Set (Fin n)) :
    ∃ w : Fin (n + 1) → ℤ, Antitone w ∧ ∀ i : Fin n, w i.castSucc = w i.succ ↔ i ∈ S := by
  classical
  let c (i : Fin (n + 1)) : Finset (Fin n) := Finset.univ.filter fun j ↦ (j : ℕ) < i ∧ j ∉ S
  have hc {i i' : Fin (n + 1)} (h : i ≤ i') : c i ⊆ c i' := fun j hj ↦ by
    simp only [c, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans_le (Fin.le_iff_val_le_val.mp h), hj.2⟩
  refine ⟨fun i ↦ -((c i).card : ℤ), fun i i' h ↦ by simpa using Finset.card_le_card (hc h),
    fun i ↦ ?_⟩
  simp only [neg_inj, Int.natCast_inj]
  constructor
  · -- If `i ∉ S`, then `i` is counted at `i.succ` but not at `i.castSucc`.
    intro h
    by_contra hi
    have hlt : c i.castSucc ⊂ c i.succ :=
      (Finset.ssubset_iff_of_subset (hc (Fin.castSucc_le_succ i))).mpr ⟨i, by simp [c, hi]⟩
    exact (Finset.card_lt_card hlt).ne h
  · intro hi
    congr 1
    ext j
    simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
    refine ⟨fun ⟨_, hjS⟩ ↦ ⟨by omega, hjS⟩, fun ⟨_, hjS⟩ ↦ ⟨?_, hjS⟩⟩
    exact lt_of_le_of_ne (by omega) fun h ↦ hjS (Fin.ext h ▸ hi)

/-- If every adjacent drop `h i.castSucc - h i.succ` is at least `d`, then the drop from `a` to
`b ≥ a` is at least `d (b - a)`. -/
theorem mul_sub_le_sub_of_le_sub_succ {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {m : ℕ} {h : Fin (m + 1) → α} {d : α}
    (hh : ∀ i : Fin m, d ≤ h i.castSucc - h i.succ) {a b : Fin (m + 1)} (hab : a ≤ b) :
    d * (((b : ℕ) : α) - (a : ℕ)) ≤ h a - h b := by
  have hg : Antitone fun x : Fin (m + 1) => h x + d * ((x : ℕ) : α) :=
    Fin.antitone_iff_succ_le.2 fun i => by
      have := hh i
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      linarith
  have := hg hab
  linarith

/-- If `c + b i.succ ≤ b i.castSucc` for every `i`, with `c ≤ 0`, then `n * c + b l ≤ b i` for
`i ≤ l`. -/
theorem mul_add_le_of_forall_add_succ_le {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {n : ℕ} {b : Fin (n + 1) → α} {c : α} (hc : c ≤ 0)
    (h : ∀ i : Fin n, c + b i.succ ≤ b i.castSucc) {i l : Fin (n + 1)} (hil : i ≤ l) :
    n * c + b l ≤ b i := by
  have h₁ := mul_sub_le_sub_of_le_sub_succ (fun i ↦ le_sub_iff_add_le.2 (h i)) hil
  have h₂ : ((l : ℕ) : α) - (i : ℕ) ≤ n :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l.is_le)
  linarith [mul_le_mul_of_nonpos_left h₂ hc]

/-- If a vector followed by at least one zero is weakly decreasing, then the vector is weakly
decreasing with nonnegative entries. -/
theorem antitone_and_nonneg_of_antitone_extend_castLE {α : Type*} [Preorder α] [Zero α] {m n : ℕ}
    (h : m < n) {a : Fin m → α} (ha : Antitone (Function.extend (castLE h.le) a 0)) :
    Antitone a ∧ ∀ i, 0 ≤ a i := by
  have hinj := castLE_injective h.le
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simpa only [hinj.extend_apply] using ha ((castLE_le_castLE_iff h.le).2 hij)
  · have := ha (show castLE h.le i ≤ ⟨m, h⟩ by simp [le_def, i.is_lt.le])
    rwa [hinj.extend_apply, extend_castLE_apply, dite_eq_right (lt_irrefl m),
      Pi.zero_apply] at this

end Fin

/-- If an antitone tuple `a` of length `n + 1` drops by more than `n • c` in total, then for some
position `i` the tuple stays antitone when `c` is subtracted from its entries before `i + 1`. -/
theorem Antitone.exists_antitone_sub_indicator_Iio {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {n : ℕ} {a : Fin (n + 1) → M} (ha : Antitone a) {c : M}
    (h : n • c < a 0 - a (Fin.last n)) :
    ∃ i : Fin n, Antitone (a - (Set.Iio i.succ).indicator fun _ ↦ c) := by
  -- The drops between adjacent positions add up to the total drop, so one of them exceeds `c`.
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), c < a i.castSucc - a i.succ :=
    Finset.exists_lt_of_sum_lt (by
      rwa [Fin.sum_univ_castSucc_sub_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin])
  refine ⟨i, Fin.antitone_iff_succ_le.2 fun j ↦ ?_⟩
  have hj := ha j.castSucc_le_succ
  simp only [Pi.sub_apply, Set.indicator_apply, Set.mem_Iio, Fin.succ_lt_succ_iff,
    Fin.castSucc_lt_succ_iff]
  obtain hji | rfl | hij := lt_trichotomy j i
  · simpa [hji, hji.le] using hj
  · simpa using (lt_sub_comm.1 hi).le
  · simpa [hij.not_gt, hij.not_ge] using hj
