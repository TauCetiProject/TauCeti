/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.TransitionCount
public import TauCeti.Data.Nat.Nth

/-!
# The successor array of a sequence

For a sequence `x : ℕ → α`, its successor array records, for each value `a`, the values that
follow successive visits to `a`. Together with `x 0`, this array determines the original sequence.
The reconstruction is total: entries after the last genuine visit use the junk value supplied by
`Nat.nth`, but the round-trip theorem never reads them.

## Main definitions

* `TauCeti.visitCount`: the number of visits to a value before a given index.
* `TauCeti.visitTime`: the index of a given visit to a value.
* `TauCeti.successorArray`: the values following successive visits to each value.
* `TauCeti.visitedSuccessorArray`: the successor array with the rows of unvisited values reset to
  constants.
* `TauCeti.visitCell`: the cell of the successor array a sequence uses at a given time.
* `TauCeti.pathOfSuccessors`: reconstruction from an initial value and successor array.

## Main results

* `TauCeti.cast_visitCount_eq_sum_indicator`: a visit count is the sum of the indicator of the
  visited value along the sequence.
* `TauCeti.visitCount_monotone`: visit counts are monotone in the horizon.
* `TauCeti.visitCount_add`: a visit count splits at any intermediate index.
* `TauCeti.sum_range_eq_sum_visitCount_smul`: a sum along a prefix of a sequence, grouped by value
  and weighted by the visit counts.
* `TauCeti.visitTime_eq_of_eqOn`: a visit time is read off any sequence agreeing with the original
  up to that time.
* `TauCeti.successorArray_visitCount`: the defining step relation of the successor array.
* `TauCeti.visitTime_eq_iff`: the fibres of the visit times, including the junk-value branch.
* `TauCeti.successorArray_eq_successorArray_zero_of_forall_ne`: the successor row of a value the
  sequence never visits is constant, and repeats the cell the starting value indexes.
* `TauCeti.apply_visitTime_of_infinite` and `TauCeti.visitTime_strictMono_of_infinite`: visit
  times are genuine and strictly increasing when the value occurs infinitely often.
* `TauCeti.tendsto_visitCount_atTop`: the visit counts of a value occurring infinitely often tend
  to infinity.
* `TauCeti.apply_visitTime_of_le` and `TauCeti.visitTime_lt_visitTime_of_le`: the same two facts
  below a visit that is known to exist.
* `TauCeti.visitTime_eq_add_of_forall_ne`: the visit times of a sequence are read off its tail after
  a stretch that avoids the value.
* `TauCeti.visitTime_lt_of_lt_visitCount`: a visit indexed below a visit count is realised before
  the horizon.
* `TauCeti.apply_visitTime_of_lt_visitCount`: such an index names a genuine visit.
* `TauCeti.visitCount_visitTime_of_lt_visitCount`: exactly the indexed number of visits precede
  that visit.
* `TauCeti.occCount_succ_add_zero_eq_visitCount_add_last`: the arrival/departure balance of a
  finite prefix.
* `TauCeti.successorArray_pathOfSuccessors_of_lt_visitCount`: a reconstruction consumes exactly the
  successor entries it was prescribed.
* `TauCeti.eq_pathOfSuccessors`: the uniqueness principle for the reconstruction.
* `TauCeti.pathOfSuccessors_successorArray`: reconstruction inverts the successor decomposition.
* `TauCeti.visitCell_injective`: distinct times use distinct cells.
* `TauCeti.eqOn_iff_successorArray_visitCell`: a finite initial segment of a sequence is pinned
  down by its initial value together with the successor-array entries at the cells that segment
  designates. This is the finite-horizon form of `TauCeti.eq_pathOfSuccessors`, and the form a
  finite-path event needs: the cells are read off a *reference* sequence, so they do not move with
  the sequence being described. `TauCeti.eqOn_iff_visitCell_of_apply_visitCell_eq_succ` is the same
  criterion for any array agreeing with the successor array at the cells the sequence consumes,
  such as `TauCeti.visitedSuccessorArray`.

## References

* P. Diaconis and D. Freedman, "de Finetti's theorem for Markov chains", *Annals of Probability*
  8 (1980), 115–130.
-/

public section

noncomputable section

open Function (occCount occCount_eq_sum occCount_castSucc occCount_succ)

namespace TauCeti

section Defs

variable {α : Type*}

/-- The number of times the sequence `x` visits `a` strictly before `n`. -/
def visitCount (x : ℕ → α) (a : α) (n : ℕ) : ℕ :=
  occCount (fun i : Fin n => x i.val) a

/-- The index of the `k`-th visit of `x` to `a`, or the junk value `0` if there is no such
visit. -/
def visitTime (x : ℕ → α) (a : α) (k : ℕ) : ℕ :=
  Nat.nth (fun i => x i = a) k

/-- The value immediately following the `k`-th visit of `x` to `a`. It is junk if that visit does
not exist. -/
def successorArray (x : ℕ → α) (a : α) (k : ℕ) : α :=
  x (visitTime x a k + 1)

open Classical in
/-- The successor array with the rows of the values the sequence never visits reset to a constant:
the `(a, k)`-entry is `successorArray x a k` if `x` visits `a`, and `a` itself otherwise. Unlike
`TauCeti.successorArray`, whose unvisited rows repeat a genuine successor entry, the unvisited rows
of this array carry no information about the sequence beyond the fact that it avoids them. -/
def visitedSuccessorArray (x : ℕ → α) (a : α) (k : ℕ) : α :=
  if ∃ n, x n = a then successorArray x a k else a

/-- The finite-horizon recursion used to rebuild a sequence from an initial value and a successor
array. -/
private def pathOfSuccessorsUpTo (a₀ : α) (s : α → ℕ → α) : ℕ → ℕ → α
  | 0 => fun _ => a₀
  | n + 1 => fun i =>
    if i ≤ n then pathOfSuccessorsUpTo a₀ s n i
    else
      s (pathOfSuccessorsUpTo a₀ s n n)
        (visitCount (pathOfSuccessorsUpTo a₀ s n) (pathOfSuccessorsUpTo a₀ s n n) n)

/-- The sequence rebuilt from an initial value and a successor array. -/
def pathOfSuccessors (a₀ : α) (s : α → ℕ → α) (n : ℕ) : α :=
  pathOfSuccessorsUpTo a₀ s n n

-- These private witnesses let the exported equations keep the definition bodies unexposed.
private theorem visitCount_def_private (x : ℕ → α) (a : α) (n : ℕ) :
    visitCount x a n = occCount (fun i : Fin n => x i.val) a :=
  rfl

/-- The defining equation for visit counts. -/
theorem visitCount_def (x : ℕ → α) (a : α) (n : ℕ) :
    visitCount x a n = occCount (fun i : Fin n => x i.val) a :=
  visitCount_def_private x a n

private theorem visitTime_def_private (x : ℕ → α) (a : α) (k : ℕ) :
    visitTime x a k = Nat.nth (fun i => x i = a) k :=
  rfl

/-- The defining equation for visit times. -/
theorem visitTime_def (x : ℕ → α) (a : α) (k : ℕ) :
    visitTime x a k = Nat.nth (fun i => x i = a) k :=
  visitTime_def_private x a k

private theorem successorArray_def_private (x : ℕ → α) (a : α) (k : ℕ) :
    successorArray x a k = x (visitTime x a k + 1) :=
  rfl

/-- The defining equation for an entry of the successor array. -/
theorem successorArray_def (x : ℕ → α) (a : α) (k : ℕ) :
    successorArray x a k = x (visitTime x a k + 1) :=
  successorArray_def_private x a k

open Classical in
/-- The defining equation for an entry of the visited successor array. -/
theorem visitedSuccessorArray_def (x : ℕ → α) (a : α) (k : ℕ) :
    visitedSuccessorArray x a k = if ∃ n, x n = a then successorArray x a k else a :=
  (rfl)

end Defs

section Counting

attribute [local instance] Classical.decEq

variable {α : Type*} {x y : ℕ → α} {a : α} {j k m n : ℕ}

/-- Visit counts are `Nat.count` of the visiting predicate. -/
theorem visitCount_eq_count [DecidableEq α] (x : ℕ → α) (a : α) (n : ℕ) :
    visitCount x a n = Nat.count (fun i => x i = a) n := by
  rw [visitCount, occCount_eq_sum, Nat.count_eq_card_filter_range, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if x i = a then 1 else 0) n]

/-- A visit count is the sum of the indicator of the visited value along the sequence. -/
theorem cast_visitCount_eq_sum_indicator {R : Type*} [AddCommMonoidWithOne R] (x : ℕ → α) (a : α)
    (n : ℕ) :
    (visitCount x a n : R) = ∑ k ∈ Finset.range n, ({a} : Set α).indicator 1 (x k) := by
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.natCast_card_filter]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]

@[simp, grind =]
theorem visitCount_zero (x : ℕ → α) (a : α) : visitCount x a 0 = 0 := by
  classical
  rw [visitCount_eq_count, Nat.count_zero]

/-- Visit counts are monotone in the horizon. -/
theorem visitCount_monotone (x : ℕ → α) (a : α) : Monotone (visitCount x a) := by
  classical
  intro m n hmn
  simpa only [visitCount_eq_count] using Nat.count_monotone (fun i => x i = a) hmn

/-- Visit counts before `n` depend only on sequence values before `n`. -/
theorem visitCount_congr (h : ∀ i < n, x i = y i) : visitCount x a n = visitCount y a n := by
  unfold visitCount
  apply congrArg (fun z => occCount z a)
  funext i
  exact h i.val i.isLt

/-- Splitting a visit count at the final index. -/
@[grind =]
theorem visitCount_succ [DecidableEq α] (x : ℕ → α) (a : α) (n : ℕ) :
    visitCount x a (n + 1) =
      if x n = a then visitCount x a n + 1 else visitCount x a n := by
  rw [visitCount_def, visitCount_def]
  have h := (occCount_castSucc (w := fun i : Fin (n + 1) => x i.val) a).symm
  -- Normalize the finite-word endpoints while leaving `occCount` opaque.
  change occCount (fun i : Fin (n + 1) => x i.val) a =
    occCount (fun i : Fin n => x i.val) a + (if x n = a then 1 else 0) at h
  by_cases hx : x n = a
  · rw [ite_eq_left hx] at h ⊢
    exact h
  · rw [ite_eq_right hx, Nat.add_zero] at h
    rw [ite_eq_right hx]
    exact h

/-- One more visit is counted when the sequence has the specified value. -/
@[simp]
theorem visitCount_succ_of_eq (h : x n = a) : visitCount x a (n + 1) = visitCount x a n + 1 := by
  classical
  rw [visitCount_succ, ite_eq_left h]

/-- No visit is added when the sequence has a different value. -/
@[simp]
theorem visitCount_succ_of_ne (h : x n ≠ a) : visitCount x a (n + 1) = visitCount x a n := by
  classical
  rw [visitCount_succ, ite_eq_right h]

/-- **Splitting a visit count at an intermediate index.** The visits before `m + n` are the visits
before `m` together with the visits the sequence shifted by `m` makes before `n`. -/
theorem visitCount_add (x : ℕ → α) (a : α) (m n : ℕ) :
    visitCount x a (m + n) = visitCount x a m + visitCount (fun i => x (m + i)) a n := by
  classical
  simpa only [visitCount_eq_count] using Nat.count_add (p := fun i => x i = a) m n

/-- A sequence makes at most `n` visits before time `n`. -/
theorem visitCount_le (x : ℕ → α) (a : α) (n : ℕ) : visitCount x a n ≤ n := by
  simpa only [visitCount_eq_count] using Nat.count_le (p := fun i => x i = a) (n := n)

/-- **Summing along a prefix by value.** A sum of `f (x k)` over the times `k < n` counts each
value `a` once per visit to `a` before `n`. -/
theorem sum_range_eq_sum_visitCount_smul [Fintype α] {M : Type*} [AddCommMonoid M]
    (x : ℕ → α) (f : α → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (x k) = ∑ a, visitCount x a n • f a := by
  simp only [← Finset.sum_fiberwise' (Finset.range n) x f, Finset.sum_const, visitCount_eq_count,
    Nat.count_eq_card_filter_range]

/-- **The arrival/departure balance of a finite prefix.** Reading the first `t` successors of `z`
as a word, its occurrences of `b` together with a possible occurrence of `b` at time `0` match the
visits of `z` to `b` before `t` together with a possible visit at time `t`. -/
theorem occCount_succ_add_zero_eq_visitCount_add_last (z : ℕ → α) (b : α) (t : ℕ) :
    occCount (fun i : Fin t => z (i.val + 1)) b + (if z 0 = b then 1 else 0) =
      visitCount z b t + (if z t = b then 1 else 0) := by
  classical
  have h := occCount_succ (fun i : Fin (t + 1) => z i.val) b
  -- Normalize the two endpoints of the word `fun i : Fin (t + 1) => z i`, keeping `occCount`
  -- opaque.
  have hzero : ((0 : Fin (t + 1)) : ℕ) = 0 := Fin.val_zero (n := t + 1)
  have hcomp : (fun i : Fin (t + 1) => z i.val) ∘ Fin.succ =
      fun i : Fin t => z (i.val + 1) := by
    funext i
    simp only [Function.comp_apply, Fin.val_succ]
  rw [hzero, hcomp, ← visitCount_def z b (t + 1), visitCount_succ] at h
  by_cases hzt : z t = b
  · rw [ite_eq_left hzt] at h ⊢
    exact h
  · rw [ite_eq_right hzt] at h ⊢
    rw [Nat.add_zero]
    exact h

/-- A stretch of a sequence that avoids `a` contributes nothing to its visit count. -/
theorem visitCount_eq_zero_of_forall_ne (h : ∀ i < n, x i ≠ a) : visitCount x a n = 0 := by
  classical
  simpa only [visitCount_eq_count] using Nat.count_iff_forall_not.2 h

/-- A visit count is positive exactly when the sequence visits the value before the horizon. -/
theorem visitCount_pos_iff : 0 < visitCount x a n ↔ ∃ i < n, x i = a := by
  classical
  simp only [Nat.pos_iff_ne_zero, ne_eq, visitCount_eq_count, Nat.count_iff_forall_not, not_forall,
    not_not, exists_prop]

/-- If time `r` is a visit and the sequence does not return to `x r` before `m`, its visit count
at `m` is its visit count at `r` plus that final visit. -/
theorem visitCount_eq_succ_of_forall_ne (x : ℕ → α) {r m : ℕ} (hr : r < m)
    (hne : ∀ j, r < j → j < m → x j ≠ x r) :
    visitCount x (x r) m = visitCount x (x r) r + 1 := by
  have hzero : visitCount (fun j => x (r + 1 + j)) (x r) (m - (r + 1)) = 0 := by
    apply visitCount_eq_zero_of_forall_ne
    intro j hj
    exact hne (r + 1 + j) (by omega) (by omega)
  calc visitCount x (x r) m = visitCount x (x r) (r + 1 + (m - (r + 1))) := by
        rw [Nat.add_sub_of_le hr]
    _ = visitCount x (x r) (r + 1) + visitCount (fun j => x (r + 1 + j)) (x r)
          (m - (r + 1)) := visitCount_add x (x r) (r + 1) (m - (r + 1))
    _ = visitCount x (x r) r + 1 := by rw [hzero, Nat.add_zero, visitCount_succ_of_eq rfl]

/-- A time at which `x` has value `a` is the visit indexed by the number of earlier visits. -/
@[simp]
theorem visitTime_visitCount (h : x n = a) : visitTime x a (visitCount x a n) = n := by
  classical
  rw [visitTime, visitCount_eq_count, Nat.nth_count h]

/-- **A visit time is read off any sequence agreeing with the original up to that time.** If `x`
and `y` agree through index `n`, and `n` is a visit of `y` to `a` preceded by exactly `k` earlier
visits, then `n` is the `k`-th visit of `x` as well.

This is what transfers the visit structure of a reference path to a process known only to spell
that path out over a finite horizon. -/
theorem visitTime_eq_of_eqOn (hxy : ∀ i ≤ n, x i = y i) (hy : y n = a)
    (hcount : visitCount y a n = k) : visitTime x a k = n := by
  have hxc : visitCount x a n = k := by
    rw [visitCount_congr fun i hi => hxy i hi.le, hcount]
  rw [← hxc]
  exact visitTime_visitCount ((hxy n le_rfl).trans hy)

/-- The fibres of `visitTime`, including the junk-value branch. -/
theorem visitTime_eq_iff :
    visitTime x a k = m ↔
      (x m = a ∧ visitCount x a m = k) ∨ (m = 0 ∧ ∀ n, ¬(x n = a ∧ visitCount x a n = k)) := by
  classical
  simpa only [visitTime_def, visitCount_eq_count] using
    Nat.nth_eq_iff (p := fun i => x i = a) (k := k) (m := m)

/-- If `x` visits `a` infinitely often, every visit time is a genuine visit. -/
theorem apply_visitTime_of_infinite (h : {n | x n = a}.Infinite) (k : ℕ) :
    x (visitTime x a k) = a := by
  simpa only [visitTime_def] using Nat.nth_mem_of_infinite h k

/-- The visit times of an infinitely often visited value are strictly increasing. -/
theorem visitTime_strictMono_of_infinite (h : {n | x n = a}.Infinite) :
    StrictMono (visitTime x a) := by
  have heq : visitTime x a = Nat.nth fun n => x n = a := by
    funext k
    exact visitTime_def x a k
  rw [heq]
  exact Nat.nth_strictMono h

/-- If a sequence starts at `a`, its zeroth visit to `a` occurs at time zero. -/
@[simp]
theorem visitTime_zero_of_eq (h : x 0 = a) : visitTime x a 0 = 0 := by
  rw [visitTime_def, Nat.nth_zero_of_zero h]

/-- **A value the sequence never takes has junk visit times.** Every one of them is `Nat.nth`'s
junk value `0`, so the whole successor row of such a value is read off at time zero. -/
@[simp]
theorem visitTime_eq_zero_of_forall_ne (h : ∀ n, x n ≠ a) : visitTime x a k = 0 :=
  visitTime_eq_iff.2 (Or.inr ⟨rfl, fun n hn => h n hn.1⟩)

/-- **The successor row of a value the sequence never visits is constant**, equal to the
sequence's entry at time one. -/
@[simp]
theorem successorArray_eq_of_forall_ne (h : ∀ n, x n ≠ a) : successorArray x a k = x 1 := by
  rw [successorArray_def, visitTime_eq_zero_of_forall_ne h]

/-- The zeroth successor of a value the sequence starts at is its entry at time one. -/
@[simp]
theorem successorArray_zero_of_eq (h : x 0 = a) : successorArray x a 0 = x 1 := by
  rw [successorArray_def, visitTime_zero_of_eq h]

/-- **An unvisited row of the successor array duplicates the cell `(x 0, 0)`.** The row of a value
the sequence never takes carries no information of its own: each of its entries repeats the first
successor of the value the sequence starts at.

This ties two cells of the successor array of any sequence that leaves a value unvisited, so a
reindexing that moves the second of them can break the tie, and with it the array. Whether it
does depends on the sequence;
`TauCeti.Probability.spareStateProcess_not_rowExchangeable_successorProcess` exhibits one where
it does. -/
theorem successorArray_eq_successorArray_zero_of_forall_ne (h : ∀ n, x n ≠ a) :
    successorArray x a k = successorArray x (x 0) 0 := by
  rw [successorArray_eq_of_forall_ne h, successorArray_zero_of_eq rfl]

-- The single counting step behind the `*_of_lt_visitCount` family: below the visit count at some
-- horizon there are at least that many visits in total.
private theorem lt_card_of_lt_visitCount (h : k < visitCount x a n) :
    ∀ hf : {i | x i = a}.Finite, k < hf.toFinset.card := fun hf =>
  h.trans_le (by rw [visitCount_eq_count]; exact Nat.count_le_card hf n)

/-- If `x` visits `a` only finitely often, the number of visits before a genuine visit is smaller
than the total number of visits. -/
theorem visitCount_lt_card (hf : {n | x n = a}.Finite) (hn : x n = a) :
    visitCount x a n < hf.toFinset.card :=
  lt_card_of_lt_visitCount (n := n + 1) (by rw [visitCount_succ_of_eq hn]; omega) hf

/-- A visit index below the visit count at time `n` is realised strictly before `n`. -/
theorem visitTime_lt_of_lt_visitCount (h : k < visitCount x a n) : visitTime x a k < n := by
  rw [visitTime_def]
  apply Nat.nth_lt_of_lt_count
  simpa only [visitCount_eq_count] using h

/-- A visit index below the visit count at time `n` names a genuine visit. -/
theorem apply_visitTime_of_lt_visitCount (h : k < visitCount x a n) :
    x (visitTime x a k) = a := by
  simpa only [visitTime_def] using Nat.nth_mem k (lt_card_of_lt_visitCount h)

/-- Before a realised visit indexed by `k`, there are exactly `k` earlier visits. -/
theorem visitCount_visitTime_of_lt_visitCount (h : k < visitCount x a n) :
    visitCount x a (visitTime x a k) = k := by
  simpa only [visitCount_eq_count, visitTime_def] using Nat.count_nth (lt_card_of_lt_visitCount h)

/-- **A consumed successor entry is read off any sequence agreeing with the original over the
horizon that consumes it.** Below the visit count at time `m`, the entry `successorArray x a k`
is realised at a visit before `m`, so it only sees the values of `x` up to `m`. -/
theorem successorArray_congr {m : ℕ} (hxy : ∀ i ≤ m, x i = y i) (hk : k < visitCount x a m) :
    successorArray x a k = successorArray y a k := by
  have ht : visitTime x a k < m := visitTime_lt_of_lt_visitCount hk
  have hy : visitTime y a k = visitTime x a k :=
    visitTime_eq_of_eqOn (fun i hi => (hxy i (hi.trans ht.le)).symm)
      (apply_visitTime_of_lt_visitCount hk) (visitCount_visitTime_of_lt_visitCount hk)
  rw [successorArray_def, successorArray_def, hy]
  exact hxy _ (by omega)

-- A witness for the `m`-th visit turns the `k ≤ m` hypothesis form into the `k < visitCount` one.
private theorem lt_visitCount_succ_of_le (hn : x n = a) (hcount : visitCount x a n = m)
    (hk : k ≤ m) : k < visitCount x a (n + 1) := by
  rw [visitCount_succ_of_eq hn, hcount]
  omega

/-- If some time is the `m`-th visit of `x` to `a`, then every earlier visit is realised too: for
`k ≤ m` some time is the `k`-th visit. -/
theorem exists_visitCount_of_le (h : ∃ n, x n = a ∧ visitCount x a n = m) (hk : k ≤ m) :
    ∃ n, x n = a ∧ visitCount x a n = k := by
  obtain ⟨n, hn, hcount⟩ := h
  have hlt := lt_visitCount_succ_of_le hn hcount hk
  exact ⟨visitTime x a k, apply_visitTime_of_lt_visitCount hlt,
    visitCount_visitTime_of_lt_visitCount hlt⟩

/-- If some time is the `m`-th visit of `x` to `a`, then the `k`-th visit time is a genuine visit
for every `k ≤ m`. -/
theorem apply_visitTime_of_le (h : ∃ n, x n = a ∧ visitCount x a n = m) (hk : k ≤ m) :
    x (visitTime x a k) = a := by
  obtain ⟨n, hn, hcount⟩ := h
  exact apply_visitTime_of_lt_visitCount (lt_visitCount_succ_of_le hn hcount hk)

/-- If some time is the `m`-th visit of `x` to `a`, the visit times up to `m` are strictly
increasing. -/
theorem visitTime_lt_visitTime_of_le (h : ∃ n, x n = a ∧ visitCount x a n = m) (hkj : k < j)
    (hj : j ≤ m) : visitTime x a k < visitTime x a j := by
  obtain ⟨n, hn, hcount⟩ := h
  simpa only [visitTime_def] using
    Nat.nth_lt_nth' hkj (lt_card_of_lt_visitCount (lt_visitCount_succ_of_le hn hcount hj))

/-- **Visit times after a stretch avoiding `a`.** If `x` avoids `a` before time `n` and the sequence
seen from time `n` makes its `k`-th visit to `a`, then that visit is the `k`-th visit of `x`. -/
theorem visitTime_eq_add_of_forall_ne (hne : ∀ i < n, x i ≠ a)
    (h : ∃ t, x (n + t) = a ∧ visitCount (fun i => x (n + i)) a t = k) :
    visitTime x a k = n + visitTime (fun i => x (n + i)) a k := by
  obtain ⟨t, ht, rfl⟩ := h
  have hcount : visitCount x a (n + t) = visitCount (fun i => x (n + i)) a t := by
    rw [visitCount_add, visitCount_eq_zero_of_forall_ne hne, zero_add]
  rw [← hcount, visitTime_visitCount ht, hcount, visitTime_visitCount (x := fun i => x (n + i)) ht]

/-- If `x` visits `a` infinitely often, every visit count is realised. -/
theorem exists_visitCount_of_infinite (h : {n | x n = a}.Infinite) (m : ℕ) :
    ∃ n, x n = a ∧ visitCount x a n = m := by
  refine ⟨visitTime x a m, apply_visitTime_of_infinite h m, ?_⟩
  apply (visitTime_strictMono_of_infinite h).injective
  rw [visitTime_visitCount (apply_visitTime_of_infinite h m)]

/-- If `x` visits `a` infinitely often, its number of visits to `a` before time `n` tends to
infinity with `n`. -/
theorem tendsto_visitCount_atTop (h : {n | x n = a}.Infinite) :
    Filter.Tendsto (visitCount x a) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨n, -, hn⟩ := exists_visitCount_of_infinite h b
  exact ⟨n, fun k hk => hn ▸ visitCount_monotone x a hk⟩

end Counting

section Reconstruction

variable {α : Type*} {x y : ℕ → α} {a a₀ : α} {s : α → ℕ → α} {i n : ℕ}

/-- At a visit to `a`, the sequence moves to the corresponding entry of its successor array. -/
@[simp]
theorem successorArray_visitCount_of_eq (h : x n = a) :
    successorArray x a (visitCount x a n) = x (n + 1) := by
  rw [successorArray, visitTime_visitCount h]

/-- The step relation of the successor array. -/
theorem successorArray_visitCount (x : ℕ → α) (n : ℕ) :
    successorArray x (x n) (visitCount x (x n) n) = x (n + 1) :=
  successorArray_visitCount_of_eq rfl

@[simp]
private theorem pathOfSuccessorsUpTo_zero (a₀ : α) (s : α → ℕ → α) (i : ℕ) :
    pathOfSuccessorsUpTo a₀ s 0 i = a₀ :=
  rfl

private theorem pathOfSuccessorsUpTo_succ (a₀ : α) (s : α → ℕ → α) (n i : ℕ) :
    pathOfSuccessorsUpTo a₀ s (n + 1) i =
      if i ≤ n then pathOfSuccessorsUpTo a₀ s n i
      else
        s (pathOfSuccessorsUpTo a₀ s n n)
          (visitCount (pathOfSuccessorsUpTo a₀ s n) (pathOfSuccessorsUpTo a₀ s n n) n) :=
  rfl

/-- The rebuilt sequence starts at the given initial value. -/
@[simp]
theorem pathOfSuccessors_zero (a₀ : α) (s : α → ℕ → α) : pathOfSuccessors a₀ s 0 = a₀ := by
  simpa only [pathOfSuccessors] using pathOfSuccessorsUpTo_zero a₀ s 0

private theorem pathOfSuccessorsUpTo_of_le (a₀ : α) (s : α → ℕ → α) (h : i ≤ n) :
    pathOfSuccessorsUpTo a₀ s n i = pathOfSuccessors a₀ s i := by
  induction n generalizing i with
  | zero => rw [Nat.le_zero.1 h]; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hi : i ≤ n := Nat.lt_succ_iff.1 hlt
      rw [pathOfSuccessorsUpTo_succ, ite_eq_left hi, ih hi]

/-- The recursion equation for the rebuilt sequence. -/
@[simp]
theorem pathOfSuccessors_succ (a₀ : α) (s : α → ℕ → α) (n : ℕ) :
    pathOfSuccessors a₀ s (n + 1) =
      s (pathOfSuccessors a₀ s n)
        (visitCount (pathOfSuccessors a₀ s) (pathOfSuccessors a₀ s n) n) := by
  rw [pathOfSuccessors, pathOfSuccessorsUpTo_succ,
    ite_eq_right (Nat.not_succ_le_self n),
    pathOfSuccessorsUpTo_of_le a₀ s (le_refl n),
    visitCount_congr fun i hi => pathOfSuccessorsUpTo_of_le a₀ s hi.le]

/-- A sequence satisfying the reconstruction equations is the rebuilt sequence. -/
theorem eq_pathOfSuccessors (h₀ : y 0 = a₀)
    (hstep : ∀ n, y (n + 1) = s (y n) (visitCount y (y n) n)) :
    y = pathOfSuccessors a₀ s := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using h₀
    | n + 1 =>
      have hle : ∀ i ≤ n, y i = pathOfSuccessors a₀ s i := fun i hi =>
        ih i (Nat.lt_succ_of_le hi)
      rw [hstep, pathOfSuccessors_succ, hle n (le_refl n),
        visitCount_congr fun i hi => hle i hi.le]

/-- **Every entry a rebuilt sequence has already consumed is the prescribed one.** Below the visit
count of `a` at any horizon, the successor array of the reconstruction agrees with the successor
array it was built from, even though the two may differ on unused entries. -/
theorem successorArray_pathOfSuccessors_of_lt_visitCount {k : ℕ}
    (hk : k < visitCount (pathOfSuccessors a₀ s) a n) :
    successorArray (pathOfSuccessors a₀ s) a k = s a k := by
  have hvisit : pathOfSuccessors a₀ s (visitTime (pathOfSuccessors a₀ s) a k) = a :=
    apply_visitTime_of_lt_visitCount hk
  have hcount : visitCount (pathOfSuccessors a₀ s) a
      (visitTime (pathOfSuccessors a₀ s) a k) = k :=
    visitCount_visitTime_of_lt_visitCount hk
  rw [successorArray_def, pathOfSuccessors_succ, hvisit, hcount]

/-- Rebuilding from a sequence's initial value and successor array recovers the sequence. -/
@[simp]
theorem pathOfSuccessors_successorArray (x : ℕ → α) :
    pathOfSuccessors (x 0) (successorArray x) = x := by
  symm
  exact eq_pathOfSuccessors rfl fun n => (successorArray_visitCount x n).symm

end Reconstruction

section Cells

variable {α : Type*} {w x : ℕ → α} {i n : ℕ}

/-- The cell of the successor array that `x` uses at time `n`: the value it takes there, paired
with the number of earlier visits to that value. -/
def visitCell (x : ℕ → α) (n : ℕ) : α × ℕ :=
  (x n, visitCount x (x n) n)

-- The parentheses in `(rfl)` opt out of the exported-theorem exposure check, so that this, the
-- complete computational API of `visitCell`, can be stated without exposing its body.
@[simp]
theorem visitCell_def (x : ℕ → α) (n : ℕ) : visitCell x n = (x n, visitCount x (x n) n) :=
  (rfl)

/-- **Distinct times use distinct cells.** Two times carrying the same value are separated by that
value's visit counts, which strictly increase across the earlier of the two. -/
theorem visitCell_injective (x : ℕ → α) : Function.Injective (visitCell x) := by
  classical
  have key : ∀ i j : ℕ, i < j → visitCell x i ≠ visitCell x j := by
    intro i j hij hcell
    rw [visitCell_def, visitCell_def, Prod.mk.injEq] at hcell
    obtain ⟨hval, hcount⟩ := hcell
    have hstep : visitCount x (x i) (i + 1) = visitCount x (x i) i + 1 :=
      visitCount_succ_of_eq rfl
    have hmono : visitCount x (x i) (i + 1) ≤ visitCount x (x i) j := by
      simpa only [visitCount_eq_count] using
        Nat.count_monotone (fun k => x k = x i) (Nat.succ_le_of_lt hij)
    rw [← hval] at hcount
    omega
  intro i j hcell
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hcell (key i j h)
  · exact h
  · exact absurd hcell.symm (key j i h)

/-- Along a sequence agreeing with `w` up to `n`, the successor-array entries at the cells `w`
designates are the successors `w` prescribes. -/
theorem successorArray_visitCell_eq_of_eqOn (h : ∀ i ≤ n, x i = w i) (hi : i < n) :
    successorArray x (visitCell w i).1 (visitCell w i).2 = w (i + 1) := by
  have hxi : x i = w i := h i hi.le
  have hcount : visitCount w (w i) i = visitCount x (x i) i := by
    rw [hxi]
    exact (visitCount_congr fun l hl => h l (hl.le.trans hi.le)).symm
  rw [visitCell_def, hcount, ← hxi]
  rw [successorArray_visitCount x i]
  exact h (i + 1) hi

/-- Conversely, a sequence with the same initial value as `w` whose successor-array entries at the
cells `w` designates are the ones `w` prescribes agrees with `w` up to `n`. -/
theorem eqOn_of_successorArray_visitCell_eq (h₀ : x 0 = w 0)
    (h : ∀ i < n, successorArray x (visitCell w i).1 (visitCell w i).2 = w (i + 1)) :
    ∀ i ≤ n, x i = w i := by
  have key : ∀ i ≤ n, ∀ l ≤ i, x l = w l := by
    intro i
    induction i with
    | zero => intro _ l hl; rw [Nat.le_zero.1 hl]; exact h₀
    | succ j ih =>
      intro hj l hl
      have hjn : j < n := hj
      have hprev : ∀ l ≤ j, x l = w l := ih hjn.le
      rcases Nat.lt_or_ge l (j + 1) with hlj | hlj
      · exact hprev l (Nat.lt_succ_iff.1 hlj)
      · have hlval : l = j + 1 := Nat.le_antisymm hl hlj
        have hxj : x j = w j := hprev j (le_refl j)
        have hcount : visitCount w (w j) j = visitCount x (x j) j := by
          rw [hxj]
          exact (visitCount_congr fun m hm => hprev m hm.le).symm
        have hstep := h j hjn
        rw [visitCell_def, hcount, ← hxj, successorArray_visitCount x j] at hstep
        rw [hlval]
        exact hstep
  intro i hi
  exact key n (le_refl n) i hi

/-- **The criterion of `TauCeti.eqOn_iff_successorArray_visitCell` for any array that records the
successors at the cells the sequence consumes.** Only the entries of `s` at the cells
`visitCell x i` are constrained: the remaining entries, including the unconsumed cells of a visited
row, are arbitrary. The cells a reference sequence designates are consumed by any sequence agreeing
with it, so such an `s` pins the initial segment down just as well as the successor array. -/
theorem eqOn_iff_visitCell_of_apply_visitCell_eq_succ {s : α → ℕ → α}
    (hs : ∀ i, s (visitCell x i).1 (visitCell x i).2 = x (i + 1)) (w : ℕ → α) (n : ℕ) :
    (∀ i ≤ n, x i = w i) ↔
      x 0 = w 0 ∧ ∀ i < n, s (visitCell w i).1 (visitCell w i).2 = w (i + 1) := by
  -- Along an agreement with `w` up to `i`, the cell `w` designates at `i` is the one `x` consumes.
  have hcell : ∀ i, (∀ l ≤ i, x l = w l) → s (visitCell w i).1 (visitCell w i).2 =
      successorArray x (visitCell w i).1 (visitCell w i).2 := by
    intro i hi
    have hxi : x i = w i := hi i le_rfl
    have hcount : visitCount w (w i) i = visitCount x (x i) i := by
      rw [hxi]
      exact (visitCount_congr fun l hl => hi l hl.le).symm
    have hw : visitCell w i = visitCell x i := by
      simp only [visitCell_def, Prod.mk.injEq]
      exact ⟨hxi.symm, hcount⟩
    rw [hw, hs i, visitCell_def, successorArray_visitCount]
  refine ⟨fun h => ⟨h 0 (Nat.zero_le n), fun i hi => ?_⟩, fun h => ?_⟩
  · rw [hcell i fun l hl => h l (hl.trans hi.le)]
    exact successorArray_visitCell_eq_of_eqOn h hi
  · have key : ∀ j ≤ n, ∀ i ≤ j, x i = w i := by
      intro j
      induction j with
      | zero => intro _ i hi; rw [Nat.le_zero.1 hi]; exact h.1
      | succ j ih =>
        intro hj
        refine eqOn_of_successorArray_visitCell_eq h.1 fun i hi => ?_
        rw [← hcell i fun l hl =>
          ih (Nat.le_of_succ_le hj) l (hl.trans (Nat.lt_succ_iff.1 hi))]
        exact h.2 i (hi.trans_le hj)
    exact key n le_rfl

/-- **A finite initial segment is pinned down by its initial value and the successor-array entries
at the cells it designates.** Both the cells and the prescribed successors are read off the
reference sequence `w`, so the right-hand side is a condition on `x` through finitely many entries
of its successor array at cells that do not depend on `x`. -/
theorem eqOn_iff_successorArray_visitCell (w x : ℕ → α) (n : ℕ) :
    (∀ i ≤ n, x i = w i) ↔
      x 0 = w 0 ∧ ∀ i < n, successorArray x (visitCell w i).1 (visitCell w i).2 = w (i + 1) :=
  eqOn_iff_visitCell_of_apply_visitCell_eq_succ
    (fun i => by simpa only [visitCell_def] using successorArray_visitCount x i) w n

end Cells

section VisitedRows

variable {α : Type*} {x y : ℕ → α} {a : α} {k m : ℕ}

/-- On a row the sequence visits, the visited successor array is the successor array. -/
@[simp]
theorem visitedSuccessorArray_eq_successorArray_of_mem_range (h : a ∈ Set.range x) :
    visitedSuccessorArray x a k = successorArray x a k := by
  rw [visitedSuccessorArray_def]
  split
  · rfl
  · rename_i hnot
    exact (hnot (Set.mem_range.1 h)).elim

/-- On a row the sequence never visits, the visited successor array is constant, equal to the row's
own value. -/
@[simp]
theorem visitedSuccessorArray_eq_self_of_not_mem_range (h : a ∉ Set.range x) :
    visitedSuccessorArray x a k = a := by
  rw [visitedSuccessorArray_def]
  split
  · rename_i hmem
    exact (h (Set.mem_range.2 hmem)).elim
  · rfl

/-- At every cell consumed by a sequence, its visited successor array records the next value. -/
theorem visitedSuccessorArray_visitCell (x : ℕ → α) (n : ℕ) :
    visitedSuccessorArray x (visitCell x n).1 (visitCell x n).2 = x (n + 1) := by
  simp only [visitCell_def, visitedSuccessorArray_eq_successorArray_of_mem_range ⟨n, rfl⟩]
  exact successorArray_visitCount x n

/-- Rebuilding from a sequence's initial value and visited successor array recovers the sequence. -/
@[simp]
theorem pathOfSuccessors_visitedSuccessorArray (x : ℕ → α) :
    pathOfSuccessors (x 0) (visitedSuccessorArray x) = x := by
  symm
  exact eq_pathOfSuccessors rfl fun n => by
    simpa only [visitCell_def] using (visitedSuccessorArray_visitCell x n).symm

/-- **A consumed entry of the visited successor array is read off any sequence agreeing with the
original over the horizon that consumes it.** A row with a visit before `m` is visited by both
sequences, so this is `TauCeti.successorArray_congr`. -/
theorem visitedSuccessorArray_congr (hxy : ∀ i ≤ m, x i = y i) (hk : k < visitCount x a m) :
    visitedSuccessorArray x a k = visitedSuccessorArray y a k := by
  have hx := apply_visitTime_of_lt_visitCount hk
  have hy : y (visitTime x a k) = a :=
    (hxy _ (visitTime_lt_of_lt_visitCount hk).le).symm.trans hx
  rw [visitedSuccessorArray_eq_successorArray_of_mem_range ⟨_, hx⟩,
    visitedSuccessorArray_eq_successorArray_of_mem_range ⟨_, hy⟩]
  exact successorArray_congr hxy hk

end VisitedRows

end TauCeti

end

end
