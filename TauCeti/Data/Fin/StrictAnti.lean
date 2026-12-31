/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Strictly antitone sequences indexed by `Fin n`

A sequence `f : Fin n → α` is strictly antitone when it strictly decreases along the indices.  This
file records facts about such sequences, used for beta-numbers of Young diagrams, the Pieri rule for
Schur polynomials, the ordered eigenvalue chambers of random matrices, and the action levels of
broken Floer trajectories.

Over `ℕ` a strictly antitone sequence drops by at least one at each step, so it drops by at least
the index gap: `StrictAnti.add_sub_le_nat`.  This is what makes a strictly decreasing sequence of
`n` natural numbers a sequence of beta-numbers of a Young diagram.  The increasing analogue indexed
by all of `ℕ` is `StrictMono.add_le_nat`.

Over any linear order, an *injective* sequence becomes strictly antitone after precomposition with
Mathlib's decreasing sort `Tuple.sortDesc` (`Function.Injective.strictAnti_sortDesc`), and over any
partial order a permutation with this property is unique (`StrictAnti.perm_eq`): sorting into
decreasing order is possible and unambiguous.

Reversing the indices with `Fin.revPerm` exchanges the two orders: the strictly decreasing tuples
are exactly the tuples that become strictly increasing after precomposition with `Fin.revPerm`
(`TauCeti.setOf_strictMono_comp_revPerm`).

The entry at `i` of a strictly antitone sequence has exactly `i` larger entries
(`StrictAnti.card_filter_lt_apply`) and `n - 1 - i` smaller ones
(`StrictAnti.card_filter_apply_lt`).

## Main results

* `StrictAnti.add_sub_le_nat`: a strictly antitone sequence of naturals drops by at least the index
  gap.
* `StrictAnti.eq_zero_of_apply_one_notMem_Ioo`: a strictly antitone chain with no value strictly
  between its ends has a single step.
* `Function.Injective.strictAnti_sortDesc`: `Tuple.sortDesc` sorts an injective sequence into
  strictly decreasing order.
* `StrictAnti.perm_eq`: the sorting permutation is unique.
* `StrictAnti.card_filter_lt_apply`, `StrictAnti.card_filter_apply_lt`: the numbers of entries
  larger and smaller than a given one.
* `TauCeti.setOf_strictMono_comp_revPerm`: the strictly decreasing tuples form the strictly
  increasing chamber of `Fin.revPerm`.
-/

public section

open Equiv

variable {n : ℕ} {α : Type*}

/-- **A strictly antitone sequence of naturals drops by at least the index gap**: it loses at least
one unit at each step, hence at least `j - i` units between the indices `i ≤ j`. -/
theorem StrictAnti.add_sub_le_nat {η : Fin n → ℕ} (hη : StrictAnti η) {i j : Fin n}
    (hij : i ≤ j) : η j + ((j : ℕ) - (i : ℕ)) ≤ η i := by
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih => grind [hη (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hj⟩ by simp)]

/-- **A strictly decreasing chain with no value strictly between its ends has one step.** If
`f : Fin (n + 2) → α` is strictly antitone and `f 1` does not lie strictly between the last value
and the first, then `n = 0`: otherwise `1` is an index strictly between `0` and the last. -/
theorem StrictAnti.eq_zero_of_apply_one_notMem_Ioo [Preorder α] {f : Fin (n + 2) → α}
    (hf : StrictAnti f) (h : f 1 ∉ Set.Ioo (f (Fin.last (n + 1))) (f 0)) : n = 0 := by
  by_contra hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact h ⟨hf (by simp [Fin.lt_def]), hf (by simp)⟩

/-- **Sorting into decreasing order.**  Precomposing an injective sequence indexed by `Fin n` with
its decreasing sort `Tuple.sortDesc` makes it strictly antitone. -/
theorem Function.Injective.strictAnti_sortDesc [LinearOrder α] {f : Fin n → α}
    (hf : Function.Injective f) : StrictAnti (f ∘ Tuple.sortDesc f) :=
  (Tuple.antitone_sortDesc f).strictAnti_of_injective (hf.comp (Tuple.sortDesc f).injective)

/-- **The sorting permutation is unique.**  Two permutations of the indices that both make a
sequence strictly antitone are equal. -/
theorem StrictAnti.perm_eq [PartialOrder α] {f : Fin n → α} {τ₁ τ₂ : Perm (Fin n)}
    (h₁ : StrictAnti (f ∘ τ₁)) (h₂ : StrictAnti (f ∘ τ₂)) : τ₁ = τ₂ :=
  Equiv.ext <| congrFun <| ((τ₁.injective_comp f).mp h₁.injective).comp_left
    (Tuple.unique_antitone h₁.antitone h₂.antitone)

open Finset in
/-- The entry at `i` of a strictly antitone sequence has exactly `i` larger entries. -/
theorem StrictAnti.card_filter_lt_apply [Preorder α] [DecidableLT α] {f : Fin n → α}
    (hf : StrictAnti f) (i : Fin n) : #{j | f i < f j} = (i : ℕ) := by
  simp only [hf.lt_iff_gt, filter_gt_eq_Iio, Fin.card_Iio]

open Finset in
/-- The entry at `i` of a strictly antitone sequence of length `n` has exactly `n - 1 - i` smaller
entries. -/
theorem StrictAnti.card_filter_apply_lt [Preorder α] [DecidableLT α] {f : Fin n → α}
    (hf : StrictAnti f) (i : Fin n) : #{j | f j < f i} = n - 1 - (i : ℕ) := by
  simp only [hf.lt_iff_gt, filter_lt_eq_Ioi, Fin.card_Ioi]

namespace TauCeti

/-- The strictly decreasing tuples form the strictly increasing chamber of the order-reversing
permutation `Fin.revPerm`. -/
theorem setOf_strictMono_comp_revPerm [Preorder α] :
    {x : Fin n → α | StrictMono (x ∘ Fin.revPerm)} = {x | StrictAnti x} := by
  ext x
  have hrev : ⇑(Fin.revPerm : Equiv.Perm (Fin n)) = Fin.rev := funext Fin.revPerm_apply
  simp only [Set.mem_ofPred_eq, hrev]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h (Fin.rev_lt_rev.mpr hab)⟩
  simpa using h (Fin.rev_lt_rev.mpr hab)

end TauCeti
