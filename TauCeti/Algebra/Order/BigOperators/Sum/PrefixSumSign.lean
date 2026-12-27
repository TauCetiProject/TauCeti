/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Algebra.Order.BigOperators.Dominance
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts

/-!
# Signs of weighted sums through the prefix sums of the weights

Let `w : Fin n → M` be a tuple of signed weights in an ordered module, with prefix sums
`W k = TauCeti.prefixSum k w` and total `W n = ∑ i, w i`. Summation by parts gives the sign of
`∑ i, a i • w i` from conditions on the prefix sums alone, with no sign condition on the
individual weights:

* if all `W k` are nonnegative, then `0 ≤ ∑ i, a i • w i` for every nonnegative antitone `a`;
* if all `W k` are at most the total, then `0 ≤ ∑ i, b i • w i` for every nonnegative monotone
  `b`;
* if `0 ≤ W k ≤ W n` for all `k`, then `0 ≤ ∑ i, g i • w i` for every nonnegative `g` that is
  antitone up to some index and monotone after it, and `∑ i, x i • w i` lies between
  `c • ∑ i, w i` and `d • ∑ i, w i` for every monotone `x` with values between `c` and `d`.

These are the two summations by parts in the proof of the Jensen–Steffensen inequality.

The first statement is the case `f = 0` of Abel's inequality in its comparison form,
`TauCeti.sum_range_smul_le_sum_range_smul`, restated for tuples and `TauCeti.prefixSum`; the
others follow from it by reversing the tuple and by splitting or shifting the coefficients.

## Main results

* `Antitone.sum_smul_nonneg_of_antitone_of_prefixSum_nonneg`,
  `Monotone.sum_smul_nonneg_of_monotone_of_prefixSum_le`: the two one-sided statements.
* `TauCeti.sum_smul_nonneg_of_prefixSum_nonneg_of_prefixSum_le`: the statement for a tuple that
  satisfies `g j ≤ g i` whenever `i ≤ j` and `p j` (with no restriction on `i`), and
  `g i ≤ g j` whenever `i ≤ j` and `¬p i`.
* `Monotone.smul_sum_le_sum_smul_of_monotone`, `Monotone.sum_smul_le_smul_sum_of_monotone`: the
  bounds for the weighted sum of a monotone tuple.
* `TauCeti.Dominates.sum_smul_le_sum_smul`: pairing with an antitone tuple is monotone for the
  dominance order.
-/

public section

namespace TauCeti

open Finset

variable {R M : Type*} [Ring R] [Preorder R] [IsOrderedAddMonoid R] [AddCommGroup M]
  [Preorder M] [IsOrderedAddMonoid M] [Module R M] [PosSMulMono R M] {n : ℕ}

/-- If all prefix sums of the weights `w` are nonnegative, then `0 ≤ ∑ i, a i • w i` for every
nonnegative antitone tuple `a`. The weights themselves may have any sign. -/
theorem _root_.Antitone.sum_smul_nonneg_of_antitone_of_prefixSum_nonneg
    {a : Fin n → R} {w : Fin n → M}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (hw : ∀ k, 0 ≤ prefixSum k w) :
    0 ≤ ∑ i, a i • w i := by
  -- Pad `a` and `w` by zero and apply Abel's inequality in its comparison form with `f = 0`.
  let A : ℕ → R := fun i ↦ if h : i < n then a ⟨i, h⟩ else 0
  let g : ℕ → M := fun i ↦ if h : i < n then w ⟨i, h⟩ else 0
  have h := sum_range_smul_le_sum_range_smul (f := 0) (g := g) (w := A) (N := n)
    (fun k _ ↦ by
      simpa only [Pi.zero_apply, sum_const_zero, g, ← prefixSum_eq_sum_range_dite] using hw k)
    (fun i hi ↦ by
      simpa only [A, hi, Nat.lt_of_succ_lt hi, dite_true] using
        ha (Fin.mk_le_mk.2 (Nat.le_succ i)))
    (by dsimp only [A]; split_ifs; exacts [ha0 _, le_rfl])
  have hsum : ∑ i : Fin n, a i • w i = ∑ i ∈ range n, A i • g i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ A i • g i) n]
    exact sum_congr rfl fun i _ ↦ by simp only [A, g, i.isLt, dite_true, Fin.eta]
  simpa only [hsum, Pi.zero_apply, smul_zero, sum_const_zero] using h

/-- If all prefix sums of the weights `w` are at most their total sum, then
`0 ≤ ∑ i, b i • w i` for every nonnegative monotone tuple `b`. The weights themselves may have any
sign. -/
theorem _root_.Monotone.sum_smul_nonneg_of_monotone_of_prefixSum_le {b : Fin n → R} {w : Fin n → M}
    (hb : Monotone b) (hb0 : ∀ i, 0 ≤ b i) (hw : ∀ k, prefixSum k w ≤ ∑ i, w i) :
    0 ≤ ∑ i, b i • w i := by
  -- Reverse the tuples: the prefix sums of the reversed weights are the suffix sums of `w`.
  have hrev (k : ℕ) : 0 ≤ prefixSum k fun i : Fin n ↦ w i.rev := by
    rw [prefixSum_comp_rev_eq_sum_sub]
    exact sub_nonneg.2 (hw _)
  have h := Antitone.sum_smul_nonneg_of_antitone_of_prefixSum_nonneg (a := fun i ↦ b i.rev)
    (fun i j hij ↦ hb (Fin.rev_le_rev.2 hij)) (fun i ↦ hb0 _) hrev
  exact h.trans_eq (Equiv.sum_comp Fin.revPerm fun j ↦ b j • w j)

/-- Let the prefix sums of the weights `w` lie between `0` and the total sum. If the nonnegative
tuple `g` satisfies `g j ≤ g i` whenever `i ≤ j` and `p j`, with no membership restriction on
`i`, and `g i ≤ g j` whenever `i ≤ j` and `¬p i`, then `0 ≤ ∑ i, g i • w i`. The weights
themselves may have any sign. -/
theorem sum_smul_nonneg_of_prefixSum_nonneg_of_prefixSum_le {g : Fin n → R} {w : Fin n → M}
    (p : Fin n → Prop) (hg : ∀ i, 0 ≤ g i) (hanti : ∀ i j, i ≤ j → p j → g j ≤ g i)
    (hmono : ∀ i j, i ≤ j → ¬p i → g i ≤ g j) (hw0 : ∀ k, 0 ≤ prefixSum k w)
    (hw1 : ∀ k, prefixSum k w ≤ ∑ i, w i) : 0 ≤ ∑ i, g i • w i := by
  classical
  -- Split `g` along the initial segment generated by `p`.
  let q : Fin n → Prop := fun i ↦ ∃ j, i ≤ j ∧ p j
  have hqa : Antitone fun i ↦ if q i then g i else 0 := fun i j hij ↦ by
    by_cases hj : q j
    · have hj' := hj
      obtain ⟨l, hjl, hl⟩ := hj'
      have hi : q i := ⟨l, hij.trans hjl, hl⟩
      have hji : g j ≤ g i := by
        by_cases hpj : p j
        · exact hanti i j hij hpj
        · exact (hmono j l hjl hpj).trans (hanti i l (hij.trans hjl) hl)
      simpa only [ite_eq_left hi, ite_eq_left hj] using hji
    · simp only [ite_eq_right hj]
      split_ifs
      exacts [hg i, le_rfl]
  have hqb : Monotone fun i ↦ if q i then 0 else g i := fun i j hij ↦ by
    by_cases hi : q i
    · simp only [ite_eq_left hi]
      split_ifs
      exacts [le_rfl, hg j]
    · have hj : ¬q j := fun ⟨l, hjl, hl⟩ ↦ hi ⟨l, hij.trans hjl, hl⟩
      simpa only [ite_eq_right hi, ite_eq_right hj] using hmono i j hij fun hp ↦ hi ⟨i, le_rfl, hp⟩
  have ha := Antitone.sum_smul_nonneg_of_antitone_of_prefixSum_nonneg hqa
    (fun i ↦ by split_ifs; exacts [hg i, le_rfl]) hw0
  have hb := Monotone.sum_smul_nonneg_of_monotone_of_prefixSum_le hqb
    (fun i ↦ by split_ifs; exacts [le_rfl, hg i]) hw1
  have hsplit (i : Fin n) : g i • w i =
      (if q i then g i else 0) • w i + (if q i then 0 else g i) • w i := by
    split_ifs <;> simp
  simpa only [hsplit, sum_add_distrib] using add_nonneg ha hb

/-- If all prefix sums of the weights `w` are at most their total sum, then the weighted sum of a
monotone tuple `x` bounded below by `c` is at least `c • ∑ i, w i`. -/
theorem _root_.Monotone.smul_sum_le_sum_smul_of_monotone {x : Fin n → R} {w : Fin n → M} {c : R}
    (hx : Monotone x) (hc : ∀ i, c ≤ x i) (hw : ∀ k, prefixSum k w ≤ ∑ i, w i) :
    c • ∑ i, w i ≤ ∑ i, x i • w i := by
  have h := Monotone.sum_smul_nonneg_of_monotone_of_prefixSum_le (b := fun i ↦ x i - c)
    (fun i j hij ↦ sub_le_sub_right (hx hij) c) (fun i ↦ sub_nonneg.2 (hc i)) hw
  simpa only [sub_smul, sum_sub_distrib, ← smul_sum, sub_nonneg] using h

/-- If all prefix sums of the weights `w` are nonnegative, then the weighted sum of a monotone
tuple `x` bounded above by `c` is at most `c • ∑ i, w i`. -/
theorem _root_.Monotone.sum_smul_le_smul_sum_of_monotone {x : Fin n → R} {w : Fin n → M} {c : R}
    (hx : Monotone x) (hc : ∀ i, x i ≤ c) (hw : ∀ k, 0 ≤ prefixSum k w) :
    ∑ i, x i • w i ≤ c • ∑ i, w i := by
  have h := Antitone.sum_smul_nonneg_of_antitone_of_prefixSum_nonneg (a := fun i ↦ c - x i)
    (fun i j hij ↦ sub_le_sub_left (hx hij) c) (fun i ↦ sub_nonneg.2 (hc i)) hw
  simpa only [sub_smul, sum_sub_distrib, ← smul_sum, sub_nonneg] using h

/-- **Pairing with an antitone tuple is monotone for the dominance order.** If `a ≼ g`, that is,
the totals agree and every prefix sum of `a` is at most that of `g`, then
`∑ i, x i • a i ≤ ∑ i, x i • g i` for every antitone tuple `x`, whose entries may have any sign. -/
theorem Dominates.sum_smul_le_sum_smul {a g : Fin n → M} (h : Dominates a g) {x : Fin n → R}
    (hx : Antitone x) : ∑ i, x i • a i ≤ ∑ i, x i • g i := by
  obtain ⟨hsum, hle⟩ := dominates_iff_forall_prefixSum_le.mp h
  cases n with
  | zero => simp
  | succ n =>
    -- Subtracting the last entry of `x` makes it nonnegative and keeps the difference of the two
    -- sides, because the totals agree.
    have h0 := Antitone.sum_smul_nonneg_of_antitone_of_prefixSum_nonneg (w := g - a)
      (fun i j hij ↦ sub_le_sub_right (hx hij) (x (Fin.last n)))
      (fun i ↦ sub_nonneg.2 (hx (Fin.le_last i)))
      (fun k ↦ by simpa only [prefixSum_sub, sub_nonneg] using hle k)
    simpa only [sub_smul, Pi.sub_apply, smul_sub, sum_sub_distrib, ← smul_sum, hsum, sub_nonneg,
      sub_le_sub_iff_right] using h0

end TauCeti
